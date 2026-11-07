"""Experimental bounded, checked equality closure for polynomial tuples.

Normal forms select proposed partners only. Every edge that merges two
tuples is checked with ``implies_equal`` on their actual expressions; a
wrong index, a missed partner, or a resource cap can only lose a match.
The resulting components are justified by those edges and transitivity.
No bus semantics or new premise is introduced here.
This module is not used by the default redesign audit.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass

from src.polysolver import NO_DEFS, Defs, Expr, Implied, PolySolver


@dataclass(frozen=True)
class TupleItem:
    bus: int
    args: tuple[Expr, ...]
    normal: tuple  # one hashable proposed normal form per argument


@dataclass(frozen=True)
class EqualityEdge:
    left: int
    right: int
    proofs: tuple[Implied, ...]


@dataclass(frozen=True)
class TupleClosure:
    groups: tuple[tuple[int, ...], ...]
    edges: tuple[EqualityEdge, ...]
    comparisons: int
    proposals: int
    capped: bool


def merge_equal_tuples(
    items: list[TupleItem],
    solver: PolySolver,
    defs: Defs = NO_DEFS,
    *,
    max_comparisons: int = 4096,
    max_partners: int = 8,
    max_bucket: int = 64,
) -> TupleClosure:
    """Merge only certified equal tuples, within deterministic search budgets.

    Proposed partners share a bus, arity and at least one argument normal
    form. Wide buckets (often a constant address space shared by every
    message) are ignored. The most shared arguments win, then the nearest
    earlier item. Input order is stable; components use their lowest index
    as representative. Entries with no promising partner remain singleton.

    ``comparisons`` counts calls to the polynomial checker. Syntactically
    identical expressions need no call. A partially checked edge is never
    used when the budget expires.
    """
    if min(max_comparisons, max_partners, max_bucket) < 0:
        raise ValueError("tuple matching budgets must be nonnegative")
    parents = list(range(len(items)))
    index = defaultdict(list)
    for i, item in enumerate(items):
        if len(item.args) != len(item.normal):
            raise ValueError("one proposed normal form is required per argument")
        for slot, normal in enumerate(item.normal):
            index[item.bus, len(item.args), slot, normal].append(i)

    def find(i):
        while parents[i] != i:
            parents[i] = parents[parents[i]]
            i = parents[i]
        return i

    edges, comparisons, proposals, capped = [], 0, 0, False
    exhausted = False
    for i, item in enumerate(items):
        partners = defaultdict(int)
        for slot, normal in enumerate(item.normal):
            bucket = index[item.bus, len(item.args), slot, normal]
            if len(bucket) > max_bucket:
                capped = True
                continue
            for j in bucket:
                if j < i:
                    partners[j] += 1
        candidates = sorted(partners, key=lambda j: (-partners[j], i - j, j))
        if len(candidates) > max_partners:
            capped = True
        for j in candidates[:max_partners]:
            if find(i) == find(j):
                continue
            proposals += 1
            proofs, equal = [], True
            for left, right in zip(item.args, items[j].args):
                if left == right:
                    continue
                if comparisons >= max_comparisons:
                    capped, exhausted, equal = True, True, False
                    break
                comparisons += 1
                verdict = solver.implies_equal(left, right, defs)
                if not isinstance(verdict, Implied):
                    equal = False
                    break
                proofs.append(verdict)
            if equal:
                a, b = find(i), find(j)
                parents[max(a, b)] = min(a, b)
                edges.append(EqualityEdge(i, j, tuple(proofs)))
            if exhausted:
                break
        if exhausted:
            break
    groups = defaultdict(list)
    for i in range(len(items)):
        groups[find(i)].append(i)
    return TupleClosure(
        tuple(tuple(group) for _, group in sorted(groups.items())),
        tuple(edges),
        comparisons,
        proposals,
        capped,
    )
