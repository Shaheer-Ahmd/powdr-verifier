"""Bounded uniqueness of two copies of an affine finite-root definition.

Two reference products can give finite value sets for L1 and L2. If
L1-beta*L2 = alpha*q exactly, they give a finite set of possible values
for q. Independently, reference linear-in-one-variable equations rewrite
q to an expression bounded by proved domains. Excluding every nonzero
candidate value proves q=0. Every rewrite identity is rechecked exactly.

Only small finite parameter domains are enumerated; other variables remain
symbolic and are bounded by interval arithmetic. All premises and ranges
are from the solver store. A failed search or any budget returns no proof.
"""

from __future__ import annotations

from dataclasses import dataclass

from . import poly as P
from .finite_query import reduce_parameters


@dataclass(frozen=True)
class UniquenessProof:
    premises: tuple[int, ...]
    domain_variables: tuple[int, ...]
    possible_values: tuple[int, ...]
    fits: int


def interval_excludes(lo: int, hi: int, value: int, p: int) -> bool:
    """No integer in [lo,hi] is congruent to value modulo p."""
    return -((value - lo) // p) > (hi - value) // p


def integer_interval(q, ranges, p):
    """A sound integer lift interval, with no monotonicity assumption on signs."""
    lo = hi = 0
    for monomial, coefficient in q.items():
        if sum(e for _, e in monomial) > 8:
            return None
        lower = upper = 1
        for variable, exponent in monomial:
            if variable not in ranges:
                return None
            a, b = ranges[variable]
            if not 0 <= a <= b < p:
                return None
            lower *= a**exponent
            upper *= b**exponent
        signed = coefficient if coefficient <= p // 2 else coefficient - p
        lo += min(signed * lower, signed * upper)
        hi += max(signed * lower, signed * upper)
    return lo, hi


def _root_form(solver, i):
    solver._premise_factors(i)
    premise = solver._premises[i]
    if len(premise.factors) != 2:
        return None
    a = solver._factor_poly(premise, 0)
    b = solver._factor_poly(premise, 1)
    if not a or not b:
        return None
    ac, bc = a.get((), 0), b.get((), 0)
    an = {m: c for m, c in a.items() if m}
    bn = {m: c for m, c in b.items() if m}
    if not an or not bn or P.zkey(an, solver.p) != P.zkey(bn, solver.p):
        return None
    monomial = min(an, key=P._order)
    a_scale, b_scale = an[monomial], bn[monomial]
    form = P.scale(an, pow(a_scale, -1, solver.p), solver.p)
    roots = tuple(
        sorted(
            {
                -ac * pow(a_scale, -1, solver.p) % solver.p,
                -bc * pow(b_scale, -1, solver.p) % solver.p,
            }
        )
    )
    return form, roots


def _linear_rewrites(solver, variable, query_variables):
    mono = ((variable, 1),)
    options = []
    for i in solver._coi_premise_ids(variable):
        key = solver._premise_key(i)
        if not key:
            continue
        polynomial = dict(key)
        coefficient = polynomial.pop(mono, 0)
        if not coefficient or P.variables_of(polynomial) & query_variables:
            continue
        rhs = P.scale(polynomial, -pow(coefficient, -1, solver.p), solver.p)
        # Exact certificate for variable=rhs from this reference premise.
        lhs = P.add(P.var_poly(variable), rhs, solver.p, -1)
        if lhs != P.scale(dict(key), pow(coefficient, -1, solver.p), solver.p):
            continue
        unknown = sum(v not in solver._domains for v in P.variables_of(rhs))
        options.append((unknown, len(rhs), i, coefficient, rhs))
    return sorted(options, key=lambda item: item[:3])[:16]


def bounded_uniqueness(
    solver, key: P.Key, *, max_pairs=128, max_rewrites=128, max_interval_terms=100_000
) -> UniquenessProof | None:
    """Try a tightly bounded exact-identity/interval proof of a two-variable q."""
    q = dict(key)
    if min(max_pairs, max_rewrites, max_interval_terms) < 0:
        raise ValueError("uniqueness budgets must be nonnegative")
    pairs = rewrites = interval_terms = 0
    if () in q or len(q) != 2 or any(len(m) != 1 or m[0][1] != 1 for m in q):
        return None
    qvars = P.variables_of(q)
    if len(qvars) != 2:
        return None
    x, y = sorted(qvars)
    x_forms, y_forms = [], []
    for variable, output in ((x, x_forms), (y, y_forms)):
        for i in solver._coi_premise_ids(variable)[:128]:
            shape = _root_form(solver, i)
            if shape is not None:
                output.append((i, *shape))
    for i, a, a_roots in x_forms:
        for j, b, b_roots in y_forms:
            pairs += 1
            if pairs > max_pairs:
                return None
            if i == j:
                continue
            common = [m for m in a if m in b and m not in q]
            if common:
                monomial = min(common, key=P._order)
                beta = a[monomial] * pow(b[monomial], -1, solver.p) % solver.p
            else:
                bx = b.get(((y, 1),), 0)
                ax = a.get(((x, 1),), 0)
                if not ax or not bx:
                    continue
                beta = (
                    -ax * q[((y, 1),)] * pow(q[((x, 1),)] * bx, -1, solver.p) % solver.p
                )
            difference = P.add(a, b, solver.p, -beta)
            if not difference or P.zkey(difference, solver.p) != key:
                continue
            pivot = next(iter(q))
            alpha = difference[pivot] * pow(q[pivot], -1, solver.p) % solver.p
            if difference != P.scale(q, alpha, solver.p):
                continue
            values = tuple(
                sorted(
                    {
                        (ra - beta * rb) * pow(alpha, -1, solver.p) % solver.p
                        for ra in a_roots
                        for rb in b_roots
                    }
                )
            )
            if 0 not in values:
                continue
            nonzero = tuple(v for v in values if v)
            if not nonzero:
                return UniquenessProof(tuple(sorted({i, j})), (), values, 1)
            for _, _, xi, xa, xr in _linear_rewrites(solver, x, qvars):
                for _, _, yi, ya, yr in _linear_rewrites(solver, y, qvars):
                    rewrites += 1
                    if rewrites > max_rewrites:
                        return None
                    replacements = {x: xr, y: yr}
                    rewritten = P.substitute(
                        q, replacements.get, solver.p, solver.max_terms
                    )
                    difference = P.add(q, rewritten, solver.p, -1)
                    certificate = P.add(
                        P.scale(
                            dict(solver._premise_key(xi)),
                            q[((x, 1),)] * pow(xa, -1, solver.p),
                            solver.p,
                        ),
                        P.scale(
                            dict(solver._premise_key(yi)),
                            q[((y, 1),)] * pow(ya, -1, solver.p),
                            solver.p,
                        ),
                        solver.p,
                    )
                    if difference != certificate:
                        continue
                    parameters = {
                        v for v in P.variables_of(rewritten) if solver._finite(v)
                    }
                    context = solver._finite_context(parameters, max_cases=65536)
                    if context is None:
                        continue
                    domains, coupling, fits = context
                    if fits.capped or not fits.values:
                        continue
                    ranges = {v: (d.lo, d.hi) for v, d in solver._domains.items()}
                    zero_possible, valid = False, True
                    for assignment in fits.values:
                        reduced = reduce_parameters(
                            rewritten, dict(zip(fits.variables, assignment)), solver.p
                        )
                        interval_terms += len(reduced)
                        if interval_terms > max_interval_terms:
                            return None
                        interval = integer_interval(reduced, ranges, solver.p)
                        if interval is None:
                            valid = False
                            break
                        lo, hi = interval
                        zero_possible |= not interval_excludes(lo, hi, 0, solver.p)
                        if any(
                            not interval_excludes(lo, hi, v, solver.p) for v in nonzero
                        ):
                            valid = False
                            break
                    if valid and zero_possible:
                        used = {i, j, xi, yi, *coupling}
                        read = P.variables_of(rewritten) | domains.keys()
                        return UniquenessProof(
                            tuple(sorted(used)),
                            tuple(sorted(read)),
                            values,
                            len(fits.values),
                        )
    return None
