"""Step A: the mapping w from candidate columns to terms over reference columns.

Sources, in priority order:
  1. same name     - the column exists on the reference side: maps to itself
  2. derived       - the candidate's own ``derived_columns`` recipe
  3. substitution  - ``_substitutions.json``, composed down to reference columns
  4. witness       - soundness only: read off a merged constraint, or one shared
                     term found by search
  5. lookup value  - soundness only: a column only lookups use gets 0, or the
                     root of one of its lookups' arguments

Any mapping is sound: a poor choice can only make an obligation unprovable,
never prove a wrong pass (``flip_quant``). So the heuristics here are free to
be heuristic. Same-name columns are declared in the solver and need no entry.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field

from src.polysolver import (
    Defs,
    Expr,
    Implied,
    Opaque,
    PolySolver,
    Quotient,
    find_uniform_witness,
    find_witness,
    variables,
)

from .circuit import (
    STATELESS_BUSES,
    Circuit,
    interaction_columns,
    recipe_columns,
    substitute,
)
from .tables import bounds, lookup_holds


class MissingDefinition(Exception):
    """A new After column has no definition (completeness); powdr should export one."""


@dataclass
class Mapping:
    """The witness w for one direction, plus what we learned building it."""

    # Candidate-only column -> its term over reference columns.
    defs: dict[str, Expr | Quotient | Opaque] = field(default_factory=dict)
    # Column -> which source defined it ("derived", "substitution", "witness").
    source: dict[str, str] = field(default_factory=dict)
    # Columns no source could define; their obligations stay undecided.
    unmapped: set[str] = field(default_factory=set)
    # Why each unmapped column is unmapped: "witness search failed" or "lookup-only".
    unmapped_reason: dict[str, str] = field(default_factory=dict)
    # Each witness found: (the columns that share it, the term).
    witnesses: list[tuple[list[str], Expr]] = field(default_factory=list)
    # Extra definitions of a derived column beyond the first: (column, rhs) to check.
    extra: list[tuple[str, Expr | Opaque]] = field(default_factory=list)


def completeness_mapping(
    before: Circuit, after: Circuit, subs: dict[str, Expr]
) -> Mapping:
    """w: After columns -> terms over Before columns. Raises if a column has no source."""
    m = Mapping()
    # Only After-only columns need a definition; shared ones map to themselves.
    for col in _needed(after, before):
        if not _from_derived(m, col, after, before) and not _from_subs(m, col, subs, before):
            m.unmapped.add(col)
    # powdr exports a definition for every column it adds, so a gap here is a
    # broken dump, not something to search for.
    if m.unmapped:
        raise MissingDefinition(", ".join(sorted(m.unmapped)))
    return m


def soundness_mapping(
    after: Circuit, before: Circuit, subs: dict[str, Expr], solver: PolySolver
) -> Mapping:
    """w': Before columns -> terms over After columns. ``solver`` holds After's premises."""
    m = Mapping()
    # Before-only columns: try the recorded sources first. A recipe is only a
    # suggestion here (any value is sound), and an opaque one is a value
    # PolySolver can't look into, so those columns get a value of our own below.
    left = [
        col
        for col in _needed(before, after)
        if not _from_derived(m, col, before, after, skip_opaque=True)
        and not _from_subs(m, col, subs, after)
    ]
    # A column used only by lookups (no constraint mentions it) has nothing for
    # the witness search to check against. Typically it is a free column whose
    # range check the pass dropped. Its value is ours to choose; we pick one
    # that makes each of its lookups a row (or switches it off), and the sweep
    # evaluates those lookups.
    in_constraints = _constraint_columns(before)  # candidate columns in algebraic constraints
    lookup_only = [col for col in left if col not in in_constraints]
    interactions = _interactions_by_column(before, lookup_only)
    defs = solver.make_defs(m.defs) if lookup_only else None
    for col in lookup_only:
        v = _lookup_only_value(col, interactions[col], solver, defs)
        if v is None:
            m.unmapped.add(col)
            m.unmapped_reason[col] = "lookup-only"
            continue
        m.defs[col] = v
        m.source[col] = "lookup-only zero" if v == 0 else "lookup-only root"
        defs = solver.extend_defs(defs, {col: v})  # later columns may share a lookup
    left = [col for col in left if col in in_constraints]
    # What is left was merged away with no hint (e.g. the is-zero inverse
    # markers). Each group of such columns gets its own witness.
    for group in _groups(left, before.constraints):
        targets = [c for c in before.constraints if variables(c) & group]
        shortlist = _shortlist(after, before, targets)  # After-only columns, e.g. free_var
        # First: read inv_i := f or f * x_i off After's f * (x_1' + ... + x_n') + c.
        w = find_witness(solver, m.defs, group, targets, shortlist)
        # if w is None: # we don't need the fallback - `find_witness` covers `find_uniform_witness``
        #     # Fallback: one After column for all of them (e.g. a renamed column).
        #     r = find_uniform_witness(solver, m.defs, group, targets, shortlist)
        #     w = None if r is None else dict.fromkeys(group, r)
        source = "witness"
        if w is None:
            # E.g. the markers of a gadget a pass dropped: only their own
            # booleanity is left, which 0 satisfies.
            w, source = _zero_witness(solver, m.defs, group, targets), "witness zero"
        if w is None:
            m.unmapped |= group  # reported, never guessed
            for col in group:
                m.unmapped_reason[col] = "witness search failed"
            continue
        m.defs.update(w)
        for col in group:
            m.source[col] = source
        # Report one entry per distinct term: in the linear case all inv_i share
        # f (one entry), in the squared case each has its own f * x_i.
        shared: dict[str, tuple[list[str], Expr]] = {}  # repr(term) -> (columns, term)
        for col in sorted(group):
            shared.setdefault(repr(w[col]), ([], w[col]))[0].append(col)
        m.witnesses += shared.values()
    return m


def _interactions_by_column(c: Circuit, cols: list[str]) -> dict[str, list[dict]]:
    """For each of ``cols``, the interactions of ``c`` that mention it (one pass)."""
    out: dict[str, list[dict]] = {col: [] for col in cols}
    if not cols:
        return out
    for bi in c.bus_interactions:
        for col in interaction_columns(bi) & out.keys():
            out[col].append(bi)
    return out


def _zero_witness(
    solver: PolySolver, defs: dict[str, Expr | Opaque], group: set[str], targets: list[Expr]
) -> dict[str, int] | None:
    """Every column of ``group`` at 0, if PolySolver then proves every target."""
    zeros = dict.fromkeys(group, 0)
    with_zeros = solver.make_defs({**defs, **zeros})
    if all(isinstance(solver.implies(t, with_zeros), Implied) for t in targets):
        return zeros
    return None


def _lookup_only_value(
    col: str, interactions: list[dict], solver: PolySolver, defs: Defs
) -> int | None:
    """A value for a column only lookups use: 0, then the roots of their arguments.

    Any value is sound (``flip_quant``); a useful one makes every lookup a
    row or switches it off. Roots of the arguments with the tightest bound
    come first: 0 is a row of every range table, so meeting the tightest
    check exactly leaves the slack to the wider ones. None if a stateful
    interaction uses the column (Step C) or no candidate works.
    """
    if not interactions or any(bi["id"] not in STATELESS_BUSES for bi in interactions):
        return None
    args = [
        (bounds(bi).get(i, math.inf), arg)
        for bi in interactions
        for i, arg in enumerate(bi["args"])
    ]
    args.sort(key=lambda t: t[0])  # stable: unbounded ones last, in order
    roots = (solver.linear_root(arg, col, defs) for _, arg in args)
    for v in dict.fromkeys([0, *(r for r in roots if r is not None)]):
        with_v = solver.extend_defs(defs, {col: v})
        if all(lookup_holds(solver, bi, with_v) for bi in interactions):
            return v
    return None


def _needed(cand: Circuit, ref: Circuit) -> list[str]:
    """Candidate columns the obligations mention that the reference lacks.

    Obligations are the candidate's constraints and its stateless interactions.
    """
    cols = _constraint_columns(cand)
    for bi in cand.stateless:
        cols |= interaction_columns(bi)
    return sorted(cols - ref.columns)


def _constraint_columns(c: Circuit) -> set[str]:
    return (
        set().union(*(variables(e) for e in c.constraints)) if c.constraints else set()
    )


def _from_derived(
    m: Mapping, col: str, cand: Circuit, ref: Circuit, skip_opaque: bool = False
) -> bool:
    """Define ``col`` by its ``derived_columns`` recipe, if it has one.

    With ``skip_opaque`` (soundness), recipes PolySolver can't look into are
    ignored, so a column with only those is left for the other sources.
    """
    defs = [_recipe_def(r, ref.columns) for r in cand.derived.get(col, [])]
    if skip_opaque:
        defs = [d for d in defs if not isinstance(d, Opaque)]
    if not defs:
        return False
    m.defs[col], m.source[col] = defs[0], "derived"
    m.extra += [(col, d) for d in defs[1:]]  # pick one; the rest become obligations
    return True


def _recipe_def(recipe: dict, ref_columns: frozenset[str]) -> Expr | Quotient | Opaque:
    """A recipe as a definition PolySolver accepts (a translation of syntax only).

    Constants are polynomials. QuotientOrZero(n, d) is PolySolver's Quotient,
    if n and d mention only reference columns (D2); rule Q reads it. IfEqZero
    and anything else become Opaque: still a valid witness, but PolySolver
    never looks inside.
    """
    if set(recipe) == {"Constant"}:
        return recipe["Constant"]
    if set(recipe) == {"QuotientOrZero"}:
        n, d = recipe["QuotientOrZero"]
        if variables(n) | variables(d) <= ref_columns:
            return Quotient(n, d)
    return Opaque(recipe)


def _from_subs(m: Mapping, col: str, subs: dict[str, Expr], ref: Circuit) -> bool:
    """Define ``col`` from the substitutions file, if it resolves to ref columns."""
    rhs = _compose(col, subs, ref, set())
    if rhs is None:
        return False
    m.defs[col], m.source[col] = rhs, "substitution"
    return True


def _compose(
    col: str, subs: dict[str, Expr], ref: Circuit, seen: set[str]
) -> Expr | None:
    """Follow substitutions until only reference columns remain, or give up.

    The file covers the whole pipeline, so a replacement can mention a column
    that was itself eliminated later (x -> y, y -> z). We chase such chains;
    ``seen`` stops a cycle from looping forever.
    """
    if col in seen or col not in subs:
        return None
    rhs = subs[col]
    inner = {}
    # Resolve every column of the replacement the reference doesn't have.
    for v in variables(rhs) - ref.columns:
        sub = _compose(v, subs, ref, seen | {col})
        if sub is None:
            return None
        inner[v] = sub
    return substitute(rhs, inner)


def _groups(cols: list[str], constraints: list[Expr]) -> list[set[str]]:
    """Split unknown columns into groups that share a constraint (union-find).

    One block can contain several merged gadgets, each needing its own
    witness. Columns that appear together in a constraint belong to the same
    gadget, so they share one search.
    """
    parent = {c: c for c in cols}

    def find(c: str) -> str:
        # Walk up to the group's root, shortening the path as we go.
        while parent[c] != c:
            parent[c] = parent[parent[c]]
            c = parent[c]
        return c

    # Merge all unknowns that occur in the same constraint.
    for e in constraints:
        hit = [c for c in variables(e) if c in parent]
        for c in hit[1:]:
            parent[find(c)] = find(hit[0])
    groups: dict[str, set[str]] = {}
    for c in cols:
        groups.setdefault(find(c), set()).add(c)
    return list(groups.values())


def _shortlist(ref: Circuit, cand: Circuit, targets: list[Expr]) -> list[str]:
    """Reference columns the candidate lacks; those whose recipe touches the targets first."""
    # A merged column is usually replaced by a column the pass added.
    new = sorted(ref.columns - cand.columns)
    touched = set().union(*(variables(t) for t in targets)) if targets else set()

    # The added column's recipe is a strong hint: free_var_123 is defined from
    # cmp and the limbs, the same columns the inverse markers' constraint uses.
    def related(col: str) -> bool:
        return any(recipe_columns(r) & touched for r in ref.derived.get(col, []))

    # Order only affects speed: every candidate is checked by implies anyway.
    return sorted(new, key=lambda c: not related(c))
