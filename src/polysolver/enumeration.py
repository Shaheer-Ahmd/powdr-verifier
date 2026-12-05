"""Searches over the solutions of a small polynomial system with finite domains.

Stdlib only, and standalone: polynomials and finite domains, nothing else.

Let S be the assignments a in the product of the domains with q(a) = 0 mod p
for every q in polys. Three questions about S, with one search:

fixed_values(polys, domains, p, max_nodes): which variables take one value
across all of S.
- Sound: Fixed(values) and GaveUp(values) map x to v only if a(x) = v for
  every a in S. NoSolution only if S is empty.
- Complete, relative to its input: Fixed(values) maps every x that takes one
  value across all of S. GaveUp means the search tried more than max_nodes
  values; what it proved before that is kept.

find_case(polys, domains, p, max_nodes, bad): some a in S with bad(a).
- Found(case): bad(case) is True, and case is in S.
- AllPass: S is not empty and bad(a) is False for every a in S.
- NoSolution: S is empty. GaveUp({}): more than max_nodes values tried.
  ``bad`` is called once per a in S, until it says True.

all_cases(polys, domains, p, max_nodes): S itself.
- Solutions(cases): every a in S, each once (an empty list if S is empty).
  GaveUp({}): more than max_nodes values tried. It tries the values
  find_case tries when bad is never True.

Every variable of polys must have a domain, a tuple of field values. A
variable with a domain but in no polynomial is free.

The search: depth first, the variables in the most polynomials first (ties in
the caller's order), so polynomials are complete, and checked, early.
fixed_values stops at the second solution. Where two solutions disagree on x,
x is not fixed. For each x they agree on, another search looks for a
solution with another value of x; if there is none, x is fixed. A solution
found that way joins the comparison for the variables after x. find_case is
one search whose solutions must also pass ``bad``: x fixed is the same
question as "no solution with bad(a) = a(x) != v".
"""

from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass


@dataclass(frozen=True)
class Fixed:
    """Every variable with one value across all solutions, and that value."""

    values: dict[Hashable, int]
    nodes: int  # values tried


@dataclass(frozen=True)
class GaveUp:
    """The budget ran out: values proved fixed before then, perhaps not all."""

    values: dict[Hashable, int]
    nodes: int


@dataclass(frozen=True)
class NoSolution:
    """No assignment over the domains is a zero of every polynomial."""

    nodes: int


@dataclass(frozen=True)
class Found:
    """A solution for which ``bad`` is True."""

    case: dict[Hashable, int]
    nodes: int


@dataclass(frozen=True)
class AllPass:
    """There are solutions, and ``bad`` is False for every one of them."""

    solutions: int
    nodes: int


@dataclass(frozen=True)
class Solutions:
    """Every solution, as {variable: value}, in the search's order."""

    cases: list[dict[Hashable, int]]
    nodes: int


Result = Fixed | GaveUp | NoSolution
CaseResult = Found | AllPass | NoSolution | GaveUp


class _OverBudget(Exception):
    """The search tried more than max_nodes values."""


class _Search:
    """The depth-first search shared by fixed_values and find_case."""

    def __init__(self, polys, domains, p: int, max_nodes: int):
        polys = [tuple(q) for q in polys]
        qvars = [{x for m, _ in q for x, _ in m} for q in polys]
        for vs in qvars:
            if not vs <= domains.keys():
                raise ValueError(f"no domain for {vs - domains.keys()}")
        # A polynomial without variables holds everywhere if it is 0, else nowhere.
        self.unsat = any(not vs and sum(c for _, c in q) % p for q, vs in zip(polys, qvars))
        self.order = sorted(domains, key=lambda x: -sum(x in vs for vs in qvars))
        pos = {x: n for n, x in enumerate(self.order)}
        # Each polynomial is checked once its last variable has a value, the
        # shortest first, as (coeff, ((position, exp), ...)) terms.
        self.checks: list[list] = [[] for _ in self.order]
        for q, vs in sorted(zip(polys, qvars), key=lambda qv: len(qv[0])):
            if vs:
                terms = [(c, tuple((pos[x], e) for x, e in m)) for m, c in q]
                self.checks[max(pos[x] for x in vs)].append(terms)
        self.choices = [list(domains[x]) for x in self.order]
        self.p, self.max_nodes = p, max_nodes
        self.vals = [0] * len(self.order)
        self.nodes = 0

    def _fits(self, terms) -> bool:
        total = 0
        for c, mono in terms:
            for at, e in mono:
                c = c * pow(self.vals[at], e, self.p) % self.p
            total += c
        return total % self.p == 0

    def run(
        self, choices: list, want: int, keep: Callable[[tuple], bool] | None = None
    ) -> list[tuple[int, ...]]:
        """Up to ``want`` solutions from ``choices`` that ``keep`` accepts, without recursion."""
        n = len(self.order)
        found: list[tuple[int, ...]] = []
        nxt = [0] * n  # per level, the next choice to try
        level = 0
        while level >= 0 and len(found) < want:
            if level == n:
                if keep is None or keep(tuple(self.vals)):
                    found.append(tuple(self.vals))
                level -= 1
            elif nxt[level] == len(choices[level]):
                nxt[level] = 0
                level -= 1
            else:
                self.vals[level] = choices[level][nxt[level]]
                nxt[level] += 1
                self.nodes += 1
                if self.nodes > self.max_nodes:
                    raise _OverBudget
                if all(self._fits(t) for t in self.checks[level]):
                    level += 1
        return found


def fixed_values(
    polys: Iterable[Iterable[tuple[tuple, int]]],
    domains: Mapping[Hashable, Sequence[int]],
    p: int,
    max_nodes: int,
) -> Result:
    """The variables every solution agrees on; see the module docstring.

    A polynomial is (monomial, coeff) pairs, a monomial ((var, exp), ...)
    with any hashable variables; the constant monomial is ().
    """
    s = _Search(polys, domains, p, max_nodes)
    if s.unsat:
        return NoSolution(0)
    n, choices = len(s.order), s.choices
    known: dict[int, int] = {}  # position -> its value in every solution
    try:
        fit = s.run(choices, 2)
        if not fit:
            return NoSolution(s.nodes)
        if len(fit) == 1:
            known = dict(enumerate(fit[0]))
        for j in range(n if len(fit) == 2 else 0):
            v = fit[0][j]
            if any(f[j] != v for f in fit):
                continue  # two solutions give it different values
            others = [u for u in choices[j] if u != v]
            found = s.run(choices[:j] + [others] + choices[j + 1 :], 1)
            if found:
                fit += found  # may show other positions vary too
            else:
                known[j] = v
    except _OverBudget:
        return GaveUp({s.order[j]: v for j, v in known.items()}, s.nodes)
    return Fixed({s.order[j]: v for j, v in known.items()}, s.nodes)


def find_case(
    polys: Iterable[Iterable[tuple[tuple, int]]],
    domains: Mapping[Hashable, Sequence[int]],
    p: int,
    max_nodes: int,
    bad: Callable[[dict[Hashable, int]], bool],
) -> CaseResult:
    """A solution a with bad(a), if there is one; see the module docstring.

    ``bad`` gets a solution as {variable: value}.
    """
    s = _Search(polys, domains, p, max_nodes)
    if s.unsat:
        return NoSolution(0)
    solutions = 0

    def keep(vals: tuple[int, ...]) -> bool:
        nonlocal solutions
        solutions += 1
        return bad(dict(zip(s.order, vals)))

    try:
        found = s.run(s.choices, 1, keep)
    except _OverBudget:
        return GaveUp({}, s.nodes)
    if found:
        return Found(dict(zip(s.order, found[0])), s.nodes)
    if not solutions:
        return NoSolution(s.nodes)
    return AllPass(solutions, s.nodes)


def all_cases(
    polys: Iterable[Iterable[tuple[tuple, int]]],
    domains: Mapping[Hashable, Sequence[int]],
    p: int,
    max_nodes: int,
) -> Solutions | GaveUp:
    """Every solution; see the module docstring."""
    s = _Search(polys, domains, p, max_nodes)
    if s.unsat:
        return Solutions([], 0)
    every = 1
    for c in s.choices:
        every *= len(c)
    try:
        found = s.run(s.choices, every + 1)
    except _OverBudget:
        return GaveUp({}, s.nodes)
    return Solutions([dict(zip(s.order, vals)) for vals in found], s.nodes)
