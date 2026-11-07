"""Rule Q for one affine occurrence of a total field quotient definition.

For f = Quotient(n, d) and q = A*f + B, prove A*n + B*d = 0 for
nonzero d, and prove B = 0 under the local assumption d = 0. Neither
branch adds assumptions to the caller's premises, domains, or caches.
The zero branch may split a written sum of bounded same-sign terms; a
strict total bound below p is essential, including for sums of squares.
"""

from __future__ import annotations

from . import poly as P
from .defs import Defs
from .expr import Expr, sum_terms, variables
from .solver import Implied, PolySolver, Unknown, Verdict
from .witness import _expr


def implies_quotient(solver: PolySolver, q: Expr, defs: Defs) -> Verdict:
    """Try Q; unsupported shapes and failed branches remain opaque/Unknown."""
    names = variables(q)
    used = [n for n in names if solver.table.var(n) in defs.quotients]
    if len(used) != 1:
        return Unknown("Q: needs exactly one quotient", "opaque")
    name = used[0]
    fv = solver.table.var(name)
    definition = defs.quotients[fv]
    base_lookup = solver._expander(defs)

    def lookup(n):
        return P.var_poly(fv) if n == name else base_lookup(n)

    try:
        qp = P.expand(q, lookup, solver.p, solver.max_terms)
        a, b = {}, {}
        for m, c in qp.items():
            power = dict(m).get(fv, 0)
            if power > 1:
                return Unknown("Q: the query is nonlinear in the quotient", "opaque")
            rest = tuple((v, e) for v, e in m if v != fv)
            (a if power else b)[rest] = c
        numerator = P.expand(
            definition.numerator, base_lookup, solver.p, solver.max_terms
        )
        denominator = P.expand(
            definition.denominator, base_lookup, solver.p, solver.max_terms
        )
        nz = P.add(
            P.mul(a, numerator, solver.p, solver.max_terms),
            P.mul(b, denominator, solver.p, solver.max_terms),
            solver.p,
        )
    except P.ExpansionLimit:
        return Unknown("Q: expansion limit", "opaque")

    # Constant denominators make one branch impossible. In particular,
    # Quotient(n, 0) is 0 even when n is nonzero.
    v1 = (
        Implied("trivial")
        if not denominator
        else solver.implies(_expr(nz, solver.table))
    )
    if not isinstance(v1, Implied):
        return Unknown(f"Q: nonzero denominator branch: {v1.note}", "opaque")
    internal = {}
    range_names = set()
    if denominator and not P.is_constant(tuple(denominator.items())):
        fork = _fork(solver)
        assumption = _internal_tag(solver, "denominator")
        split_tag = _internal_tag(solver, "split")
        internal[assumption] = ()
        parts, range_names, range_tags = nowrap_parts(solver, definition.denominator)
        internal[split_tag] = tuple(range_tags)
        fork.add_premise(definition.denominator, assumption)
        # Each part follows from the local denominator premise and the
        # ranges, before any new part is added. This keeps the inference local.
        for part in parts:
            fork.add_premise(part, split_tag)
            _solve_linear_zero(fork, part, split_tag)
        fork.propagate()
        v2 = fork.implies(_expr(b, solver.table))
    elif not denominator:
        v2 = solver.implies(_expr(b, solver.table))
    else:
        v2 = Implied("trivial")  # a nonzero constant cannot be 0
    if not isinstance(v2, Implied):
        return Unknown(f"Q: zero denominator branch: {v2.note}", "opaque")

    def sources(tags):
        return {source for tag in tags for source in internal.get(tag, (tag,))}

    # Internal assumption tags disappear when the two cases are joined.
    # A split's tags are replaced by the actual domain dependencies it read.
    premises = sources(v1.premises + v2.premises)
    solved = sources(v1.solved + v2.solved)
    solved.update(solver._solved_tags_of(q))
    solved.update(solver._solved_tags_of(definition.numerator))
    solved.update(solver._solved_tags_of(definition.denominator))
    ranges = set(v1.ranges + v2.ranges) | range_names
    defined = tuple(
        sorted(n for n in names if solver.table.var(n) not in solver.declared)
    )
    return Implied(
        "quotient-split",
        tuple(sorted(premises)),
        tuple(sorted(ranges)),
        defined,
        tuple(sorted(solved)),
    )


def _fork(solver: PolySolver) -> PolySolver:
    """An independent store with the caller's already-proved P, Dom and Sol.

    Expr trees are read-only. Domains, solved polynomials and all caches are
    independent; no premise expansion or verdict from one branch can leak.
    Dom and Sol are consequences of the same P/R by the caller's invariant,
    so carrying these facts into a stronger local context is sound.
    """
    out = type(solver)(
        solver.table,
        declared=(solver.table.name(v) for v in solver.declared),
        p=solver.p,
        max_terms=solver.max_terms,
        constants=solver._use_constants,
        one_hot=solver._use_one_hot,
        case_split=solver._use_case_split,
        case_split_trigger=solver.case_split_trigger,
        linear_combinations=solver._use_linear_combinations,
        finite_queries=solver._use_finite_queries,
        affine_uniqueness=solver._use_affine_uniqueness,
    )
    out._domains = {
        v: type(d)(d.lo, d.hi, d.values, list(d.tags))
        for v, d in solver._domains.items()
    }
    out._solved = {v: dict(rhs) for v, rhs in solver._solved.items()}
    out._solved_tag = dict(solver._solved_tag)
    out._solved_version = solver._solved_version
    out._conditional_ranges = list(solver._conditional_ranges)
    for v, indices in solver._conditional_by_var.items():
        out._conditional_by_var[v] = list(indices)
    for v, rhs in out._solved.items():
        for y in P.variables_of(rhs):
            out._occurs_in[y].add(v)
    for premise in solver._premises:
        out.add_premise(premise.expr, premise.tag)
    return out


def _internal_tag(solver: PolySolver, hint: str) -> str:
    used = {p.tag for p in solver._premises}
    used.update(t for d in solver._domains.values() for t in d.tags)
    used.update(t for tags in solver._solved_tag.values() for t in tags)
    tag = f"Q local {hint}"
    while tag in used:
        tag += "!"
    return tag


def nowrap_parts(
    solver: PolySolver, expression: Expr
) -> tuple[list[Expr], set[str], set[str]]:
    """Zero consequences of expression=0, plus range names and dependencies.

    Each syntax node denotes an integer lift of its field value. The final
    same-sign sum must have absolute value < p, so its only zero mod p is
    integer 0 and each summand is 0. A written u*u then also implies u=0.
    """
    names, tags = set(), set()

    def interval(e):
        if isinstance(e, int):
            k = e % solver.p
            k = k if k <= solver.p // 2 else k - solver.p
            return k, k
        if isinstance(e, str):
            v = solver.table.var(e)
            if v in solver._solved:
                tags.update(solver._solved_tag[v])
                return interval(_expr(solver._solved[v], solver.table))
            d = solver._domains.get(v)
            if d is None:
                return None
            names.add(e)
            tags.update(d.tags)
            return d.lo, d.hi
        if len(e) == 2:
            r = interval(e[1])
            return None if r is None else (-r[1], -r[0])
        left, op, right = e
        a, b = interval(left), interval(right)
        if a is None or b is None:
            return None
        if op == "+":
            return a[0] + b[0], a[1] + b[1]
        if op == "-":
            return a[0] - b[1], a[1] - b[0]
        if left == right:
            squares = a[0] ** 2, a[1] ** 2
            return (0 if a[0] <= 0 <= a[1] else min(squares)), max(squares)
        products = [x * y for x in a for y in b]
        return min(products), max(products)

    parts, direction, bound = [], 0, 0
    for sign, term in sum_terms(expression):
        r = interval(term)
        if r is None:
            return [], set(), set()
        lo, hi = r if sign == 1 else (-r[1], -r[0])
        if lo == hi == 0:
            continue
        here = 1 if lo >= 0 else -1 if hi <= 0 else 0
        if not here or (direction and direction != here):
            return [], set(), set()
        direction = here
        bound += max(abs(lo), abs(hi))
        if bound >= solver.p:
            return [], set(), set()
        parts.append(term)
        if (
            isinstance(term, list)
            and len(term) == 3
            and term[1] == "*"
            and term[0] == term[2]
        ):
            parts.append(term[0])  # u²=0 => u=0 over a field
    return parts, names, tags


def _solve_linear_zero(solver: PolySolver, e: Expr, tag: str) -> None:
    """Use a proved linear zero term as a checked equation for substitution."""
    nf = solver.normal_form(e)
    if nf is None or any(P.degree(m) > 1 for m, _ in nf):
        return
    polynomial = dict(nf)
    monomial = next((m for m, _ in nf if m), None)
    if monomial is None:
        return
    ((v, _),) = monomial
    coefficient = polynomial.pop(monomial)
    rhs = P.scale(polynomial, -pow(coefficient, -1, solver.p), solver.p)
    solver.add_solved(solver.table.name(v), _expr(rhs, solver.table), tag)
