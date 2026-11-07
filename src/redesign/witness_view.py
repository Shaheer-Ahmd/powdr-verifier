"""Candidate-only views for bounded, recorded piecewise witness choices.

A shared column need not retain its reference value in the existential
candidate witness. Rename it on the candidate side first, then define the
fresh name over reference columns. This keeps Defs D1--D3 intact.

This small compiler handles IfEqZero trees whose undecided tests reduce to
one affine byte column, with polynomial leaves or constant-denominator
quotients. It returns an explicit interval partition; callers must replay
*every* leaf against every candidate constraint, lookup and interface goal.
No leaf range is an unconditional reference consequence.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from src.polysolver import Implied, variables
from src.polysolver.quotient import _fork
from src.polysolver.witness import _expr

from .circuit import Circuit, substitute


@dataclass(frozen=True)
class WitnessSplit:
    node: int
    parent: int | None
    column: str
    lo: int
    hi: int
    root: int
    children: tuple[tuple[int, int, int], ...]  # child node, inclusive lo, hi
    source: tuple[str, ...]


@dataclass
class WitnessLeaf:
    node: int
    reference_ranges: tuple[tuple[str, int, int], ...]
    flat_defs: dict


@dataclass
class WitnessViewPlan:
    renamed_candidate: Circuit
    renames: dict[str, str] = field(default_factory=dict)
    recipes: dict = field(default_factory=dict)
    leaves: list[WitnessLeaf] = field(default_factory=list)
    coverage_proofs: list[WitnessSplit] = field(default_factory=list)
    issues: list[str] = field(default_factory=list)

    @property
    def supported(self):
        return not self.issues and bool(self.renames) and bool(self.leaves)


def check_witness_cover(plan):
    """Check the emitted interval tree is disjoint, complete and untruncated.

    Split source bounds and affine equalities were independently checked
    during compilation. This checks their finite tree join and the exact
    branch ranges the replay will install, including repeated-column splits.
    """
    if not plan.supported:
        return False
    splits = {split.node: split for split in plan.coverage_proofs}
    leaves = {leaf.node: leaf for leaf in plan.leaves}
    if len(splits) != len(plan.coverage_proofs) or len(leaves) != len(plan.leaves):
        return False
    if splits.keys() & leaves.keys():
        return False
    seen = set()

    def visit(node, parent, ranges):
        if node in seen:
            return False
        seen.add(node)
        if node in leaves:
            leaf = leaves[node]
            return (
                {name: (lo, hi) for name, lo, hi in leaf.reference_ranges} == ranges
                and len(leaf.reference_ranges) == len(ranges)
                and set(leaf.flat_defs) == set(plan.renames.values())
            )
        split = splits.get(node)
        if split is None or split.parent != parent:
            return False
        if not 0 <= split.lo <= split.root <= split.hi <= 255 or not split.source:
            return False
        expected = [
            (split.lo, split.root - 1),
            (split.root, split.root),
            (split.root + 1, split.hi),
        ]
        expected = [(lo, hi) for lo, hi in expected if lo <= hi]
        if [child[1:] for child in split.children] != expected:
            return False
        return all(
            visit(child, node, {**ranges, split.column: (lo, hi)})
            for child, lo, hi in split.children
        )

    return visit(0, None, {}) and seen == splits.keys() | leaves.keys()


class _NeedSplit(Exception):
    def __init__(self, column, lo, hi, root, source):
        self.column, self.lo, self.hi, self.root, self.source = (
            column,
            lo,
            hi,
            root,
            source,
        )


def _support(verdict):
    return tuple(
        sorted(
            {
                *verdict.premises,
                *verdict.solved,
                *(f"range {n}" for n in verdict.ranges),
            }
        )
    )


def _has_if(recipe):
    return (
        isinstance(recipe, dict)
        and ("IfEqZero" in recipe or any(_has_if(v) for v in recipe.values()))
        or isinstance(recipe, list)
        and any(_has_if(v) for v in recipe)
    )


def _rename_recipe(value, renames):
    if isinstance(value, str):
        return renames.get(value, value)
    if isinstance(value, list):
        return [_rename_recipe(v, renames) for v in value]
    if isinstance(value, dict):
        return {k: _rename_recipe(v, renames) for k, v in value.items()}
    return value


def _candidate_view(candidate, renames):
    return Circuit(
        candidate.label,
        [substitute(e, renames) for e in candidate.constraints],
        [
            {
                **bi,
                "mult": substitute(bi["mult"], renames),
                "args": [substitute(e, renames) for e in bi["args"]],
            }
            for bi in candidate.bus_interactions
        ],
        {
            renames.get(n, n): [_rename_recipe(r, renames) for r in rs]
            for n, rs in candidate.derived.items()
        },
        frozenset(renames.get(n, n) for n in candidate.columns),
        dict(candidate.tuple_tables),
        candidate.tuple_table_errors,
    )


def _constant(key):
    if key == ():
        return 0
    if key is not None and len(key) == 1 and key[0][0] == ():
        return key[0][1]
    return None


def _zero_test(solver, expression):
    key = solver.normal_form(expression)
    constant = _constant(key)
    if constant is not None:
        proof = solver.implies_equal(expression, constant)
        if not isinstance(proof, Implied):
            raise ValueError("constant test lacks an equality certificate")
        return constant == 0
    if key is None:
        raise ValueError("opaque test")
    linear = [(m, c) for m, c in key if m]
    if len(linear) != 1 or len(linear[0][0]) != 1 or linear[0][0][0][1] != 1:
        raise ValueError("test is not affine in one reference column")
    ((monomial, coefficient),) = linear
    column = solver.table.name(monomial[0][0])
    written = _expr(dict(key), solver.table)
    proof = solver.implies_equal(expression, written)
    bound = solver.interval(column)
    if not isinstance(proof, Implied) or bound is None:
        raise ValueError("test or reference byte range is uncertified")
    if not 0 <= bound.lo <= bound.hi <= 255:
        raise ValueError("piecewise witness partition needs a certified byte column")
    constant = dict(key).get((), 0)
    root = -constant * pow(coefficient, -1, solver.p) % solver.p
    if not bound.lo <= root <= bound.hi:
        return False
    if bound.lo == bound.hi:
        return True
    source = tuple(sorted({*_support(proof), *bound.support}))
    raise _NeedSplit(column, bound.lo, bound.hi, root, source)


def _resolve(solver, recipe, reference_columns):
    if not isinstance(recipe, dict) or len(recipe) != 1:
        raise ValueError("unsupported recipe shape")
    if "Constant" in recipe:
        value = recipe["Constant"]
        if not isinstance(value, int):
            raise ValueError("noninteger Constant recipe")
        return value % solver.p
    if "QuotientOrZero" in recipe:
        numerator, denominator = recipe["QuotientOrZero"]
        if not (variables(numerator) | variables(denominator)) <= reference_columns:
            raise ValueError("quotient leaf is not flat over reference columns")
        value = _constant(solver.normal_form(denominator))
        if value is None:
            raise ValueError("nonconstant denominator needs typed quotient leaves")
        if not isinstance(solver.implies_equal(denominator, value), Implied):
            raise ValueError("constant denominator lacks an equality certificate")
        return (
            0
            if value == 0
            else numerator
            if value == 1
            else [numerator, "*", pow(value, -1, solver.p)]
        )
    if "IfEqZero" in recipe:
        test, yes, no = recipe["IfEqZero"]
        if not variables(test) <= reference_columns:
            raise ValueError("condition is not flat over reference columns")
        return _resolve(
            solver, yes if _zero_test(solver, test) else no, reference_columns
        )
    raise ValueError("unsupported terminal recipe")


def plan_shared_recipe_witness(reference, candidate, solver, *, max_leaves=128):
    """Return a fresh candidate view and exhaustive bounded witness leaves.

    Reference recipes merely propose total witness functions. The compiler
    does not assume those recipes constrain the reference's shared columns.
    Each emitted leaf must be checked under its ``reference_ranges``; their
    union is the initial certified byte domain, as recorded by the split tree.
    """
    proposed = {
        n: reference.derived[n][0]
        for n in sorted(reference.columns & candidate.columns)
        if n not in candidate.derived
        and reference.derived.get(n)
        and _has_if(reference.derived[n][0])
    }
    used = reference.columns | candidate.columns
    renames = {}
    for name in proposed:
        fresh = "__candidate_witness__" + name
        while fresh in used or fresh in renames.values():
            fresh += "_"
        renames[name] = fresh
    plan = WitnessViewPlan(_candidate_view(candidate, renames), renames, proposed)
    if not proposed:
        plan.issues.append("no shared columns with newly recorded conditional recipes")
        return plan
    next_node = 1
    pending = [(0, None, solver, {})]
    try:
        while pending:
            node, parent, store, ranges = pending.pop()
            try:
                definitions = {
                    renames[n]: _resolve(store, recipe, reference.columns)
                    for n, recipe in proposed.items()
                }
            except _NeedSplit as split:
                intervals = [
                    (split.lo, split.root - 1),
                    (split.root, split.root),
                    (split.root + 1, split.hi),
                ]
                children = []
                for lo, hi in intervals:
                    if lo > hi:
                        continue
                    child = next_node
                    next_node += 1
                    fork = _fork(store)
                    fork.add_range(
                        split.column,
                        lo,
                        hi,
                        f"witness-view:branch{child}:{split.column}:{lo}..{hi}",
                    )
                    fork.propagate()
                    pending.append(
                        (child, node, fork, {**ranges, split.column: (lo, hi)})
                    )
                    children.append((child, lo, hi))
                plan.coverage_proofs.append(
                    WitnessSplit(
                        node,
                        parent,
                        split.column,
                        split.lo,
                        split.hi,
                        split.root,
                        tuple(children),
                        split.source,
                    )
                )
                if len(pending) + len(plan.leaves) > max_leaves:
                    raise ValueError(f"witness branch budget exceeds {max_leaves}")
            else:
                store.make_defs(definitions)  # enforce D1--D3 before exposing a leaf
                plan.leaves.append(
                    WitnessLeaf(
                        node,
                        tuple((n, lo, hi) for n, (lo, hi) in sorted(ranges.items())),
                        definitions,
                    )
                )
    except ValueError as exc:
        plan.issues.append(str(exc))
        plan.leaves.clear()
    return plan
