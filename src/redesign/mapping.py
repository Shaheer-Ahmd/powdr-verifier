"""Step A: the mapping w from candidate columns to terms over reference columns.

Sources, in priority order:
  1. same name     - the column exists on the reference side: maps to itself
  2. derived       - the candidate's own ``derived_columns`` recipe
  3. substitution  - ``_substitutions.json``, composed down to reference columns
  4. witness       - soundness only: read off a merged constraint, or one shared
                     term found by search

Any mapping is sound: a poor choice can only make an obligation unprovable,
never prove a wrong pass (``flip_quant``). So the heuristics here are free to
be heuristic. Same-name columns are declared in the solver and need no entry.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from src.polysolver import (
    Expr,
    Implied,
    InvalidDefs,
    Opaque,
    PolySolver,
    UndefinedVariable,
    UnsupportedExpr,
    find_uniform_witness,  # noqa: F401 - retained for existing witness tracing clients
    find_witness,
    variables,
)
from src.polysolver.defs import Quotient
from src.polysolver.witness import linear_root

from .circuit import (
    STATELESS_BUSES,
    Circuit,
    interaction_columns,
    recipe_columns,
    substitute,
)
from .tables import VARIABLE_RANGE_CHECKER, is_row


class MissingDefinition(Exception):
    """A new After column has no definition (completeness); powdr should export one."""


@dataclass
class Mapping:
    """The witness w for one direction, plus what we learned building it."""

    # Candidate-only column -> its term over reference columns.
    defs: dict[str, Expr | Opaque] = field(default_factory=dict)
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
    before: Circuit,
    after: Circuit,
    subs: dict[str, Expr],
    read_witnesses: dict[str, Expr] | None = None,
) -> Mapping:
    """w: After columns -> terms over Before columns. Raises if a column has no source."""
    m = Mapping()
    # Only After-only columns need a definition; shared ones map to themselves.
    for col in _needed(after, before):
        if not _from_derived(m, col, after, before) and not _from_subs(
            m, col, subs, before
        ):
            if read_witnesses and col in read_witnesses:
                m.defs[col] = read_witnesses[col]
                m.source[col] = "interface read witness"
            else:
                m.unmapped.add(col)
    for col, expression in (read_witnesses or {}).items():
        if col not in before.columns and col not in m.defs:
            m.defs[col] = expression
            m.source[col] = "interface read witness"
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
    # Before-only columns: try the recorded sources first.
    left = [
        col
        for col in _needed(before, after)
        if not _from_derived(m, col, before, after)
        and not _from_subs(m, col, subs, after)
    ]
    # A dropped column's recipe is one possible witness, not a premise. When
    # an opaque recipe blocks its obligations, a checked constant can serve
    # instead. This is soundness-only: completeness still uses every recipe.
    opaque = [col for col, rhs in m.defs.items() if isinstance(rhs, Opaque)]
    incidents = _interactions_by_column(before, opaque)
    for col in opaque:
        targets = [c for c in before.constraints if col in variables(c)]
        value = _constant_witness(solver, m.defs, col, incidents[col], targets)
        if value is not None:
            m.defs[col], m.source[col] = value, "constant witness"
            m.witnesses.append(([col], value))

    # Lookup-only columns have no algebraic target for find_witness. Try 0,
    # then roots of affine arguments, narrowest range first. Keep a candidate
    # only if every incident lookup holds; the sweep checks them again.
    in_constraints = _constraint_columns(
        before
    )  # all candidate columns in algebraic constraints
    lookup_only = [col for col in left if col not in in_constraints]
    interactions = _interactions_by_column(before, lookup_only)
    for col in left:
        if col in in_constraints:
            continue
        value = _constant_witness(solver, m.defs, col, interactions[col])
        if value is not None:
            m.defs[col] = value
            m.source[col] = "lookup-only zero" if value == 0 else "lookup-only root"
        else:
            m.unmapped.add(col)
            m.unmapped_reason[col] = "lookup-only"
    left = [col for col in left if col in in_constraints]
    # What is left was merged away with no hint (e.g. the is-zero inverse
    # markers). Each group of such columns gets its own witness.
    for group in _groups(left, before.constraints):
        targets = [c for c in before.constraints if variables(c) & group]
        shortlist = _shortlist(
            after, before, targets
        )  # After-only columns, e.g. free_var
        # First: read inv_i := f or f * x_i off After's f * (x_1' + ... + x_n') + c.
        w = find_witness(solver, m.defs, group, targets, shortlist)
        if w is None:
            w = _partial_witness(solver, m.defs, group, targets, shortlist)
        if w is None:
            m.unmapped |= group  # reported, never guessed
            for col in group:
                m.unmapped_reason[col] = "witness search failed"
            continue
        m.defs.update(w)
        for col in group:
            m.source[col] = "witness"
        # Report one entry per distinct term: in the linear case all inv_i share
        # f (one entry), in the squared case each has its own f * x_i.
        shared: dict[str, tuple[list[str], Expr]] = {}  # repr(term) -> (columns, term)
        for col in sorted(group):
            shared.setdefault(repr(w[col]), ([], w[col]))[0].append(col)
        m.witnesses += shared.values()
    return m


def _partial_witness(solver, base, group, targets, shortlist):
    """Propose zero for markers whose coefficients have disappeared.

    New reference consequences can eliminate some coefficients in a merged
    inverse gadget. The ordinary search requires every requested marker to
    remain present, so stronger premises can otherwise lose a witness. A
    vanished marker may be chosen arbitrarily; try zero, search the remaining
    markers, then check every ORIGINAL target under the combined assignment.
    Normal forms only guide this proposal, never grant a new reference fact.
    """
    try:
        defs = solver.make_defs(base)
        keys = [solver.normal_form(t, defs, free=group) for t in targets]
        if any(key is None for key in keys):
            return None
        present = {v for key in keys for monomial, _ in key for v, _ in monomial}
        active = {name for name in group if solver.table.var(name) in present}
        vanished = group - active
        if not vanished:
            return None
        zeros = {name: 0 for name in sorted(vanished)}
        remaining = (
            find_witness(solver, {**base, **zeros}, active, targets, shortlist)
            if active
            else {}
        )
        if remaining is None:
            return None
        witness = {**zeros, **remaining}
        checked = solver.make_defs({**base, **witness})
        if all(isinstance(solver.implies(t, checked), Implied) for t in targets):
            return witness
    except (InvalidDefs, UndefinedVariable):
        pass
    return None


def _interactions_by_column(c: Circuit, cols: list[str]) -> dict[str, list[dict]]:
    """For each of ``cols``, the interactions of ``c`` that mention it (one pass)."""
    out: dict[str, list[dict]] = {col: [] for col in cols}
    if not cols:
        return out
    for bi in c.bus_interactions:
        for col in interaction_columns(bi) & out.keys():
            out[col].append(bi)
    return out


def _constant_witness(
    solver: PolySolver,
    base: dict[str, Expr | Opaque],
    col: str,
    interactions: list[dict],
    targets: list[Expr] = (),
) -> int | None:
    """Try constants, checking all incident obligations against the reference.

    A stateful interaction needs the Step C witness contract, so decline it.
    No unknown table is trusted: is_row must decide every nonzero lookup.
    """
    if any(bi["id"] not in STATELESS_BUSES for bi in interactions):
        return None
    try:
        defs = solver.make_defs({k: v for k, v in base.items() if k != col})
    except InvalidDefs:
        return None

    def width(bi):
        args = bi["args"]
        if bi["id"] == VARIABLE_RANGE_CHECKER and len(args) == 2:
            bits = _constant(solver.normal_form(args[1], defs, free=(col,)))
            if bits is not None:
                return bits
        return solver.p

    candidates = [0]
    # 1 also covers booleanity-only opaque recipes. Every constraint remains
    # checked; choosing a value does not assume the recipe's meaning.
    if targets:
        candidates.append(1)
    exprs = [arg for bi in sorted(interactions, key=width) for arg in bi["args"]]
    exprs += list(targets)
    for e in exprs:
        value = linear_root(solver, e, col, defs)
        if value is not None:
            candidates.append(value)
    for value in dict.fromkeys(candidates):
        candidate = solver.make_defs({**base, col: value})
        try:
            if not all(
                isinstance(solver.implies(c, candidate), Implied) for c in targets
            ):
                continue
        except UndefinedVariable:
            continue  # another column still has no witness
        for bi in interactions:
            if _constant(solver.normal_form(bi["mult"], candidate)) == 0:
                continue
            args = [_constant(solver.normal_form(arg, candidate)) for arg in bi["args"]]
            if any(a is None for a in args) or is_row(bi["id"], args) is not True:
                break
        else:
            return value
    return None


def _constant(nf: tuple | None) -> int | None:
    """A constant normal form's value; None for an unknown or a polynomial."""
    if nf == ():
        return 0
    if nf is not None and len(nf) == 1 and nf[0][0] == ():
        return nf[0][1]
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


def _from_derived(m: Mapping, col: str, cand: Circuit, ref: Circuit) -> bool:
    """Define ``col`` by its ``derived_columns`` recipe, if it has one."""
    recipes = cand.derived.get(col)
    if not recipes:
        return False
    defs = [_recipe_def(r) for r in recipes]
    # Recipes can retain dead intermediate columns. Such a quotient is still
    # an opaque witness; its meaning is usable only when D2 is flat over Ref.
    defs = [
        Opaque(d.content)
        if isinstance(d, Quotient)
        and not (variables(d.numerator) | variables(d.denominator)) <= ref.columns
        else d
        for d in defs
    ]
    m.defs[col], m.source[col] = defs[0], "derived"
    m.extra += [(col, d) for d in defs[1:]]  # pick one; the rest become obligations
    return True


def _recipe_def(recipe: dict) -> Expr | Opaque:
    """A recipe as a definition PolySolver accepts.

    Constants are polynomials. A well-formed QuotientOrZero gets its typed
    total quotient definition; unsupported recipes stay Opaque.
    """
    if set(recipe) == {"Constant"}:
        return recipe["Constant"]
    if set(recipe) == {"QuotientOrZero"}:
        args = recipe["QuotientOrZero"]
        if isinstance(args, list) and len(args) == 2:
            try:
                for e in args:
                    variables(e)
            except UnsupportedExpr:
                return Opaque(recipe)
            return Quotient(*args)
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
