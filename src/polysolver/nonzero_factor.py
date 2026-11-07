"""Cancel reference product factors whose proved ranges exclude zero."""

from __future__ import annotations

from dataclasses import dataclass

from . import poly as P
from .divisibility import Limits, exact_quotient
from .uniqueness import integer_interval, interval_excludes


@dataclass(frozen=True)
class CancellationProof:
    premise: int
    domains: tuple[int, ...]


def cancel_nonzero_factors(solver, key, *, max_premises=64, max_factors=8):
    """Check P=F*G=0, range(F) excludes zero, and q is an exact multiple of G.

    Factor and index selection propose proofs only. Every factor is expanded
    from the reference premise; the field product, modular interval test,
    and final exact division establish the implication independently.
    A source product whose every factor is nonzero is deliberately unused.
    """
    if not key or P.is_constant(key) or min(max_premises, max_factors) <= 0:
        return None
    qvars = P.key_vars(key)
    if len(qvars) > 16:
        return None
    ids = {i for v in qvars for i in solver._coi_premise_ids(v)[:128]}
    ranked = sorted(ids, key=lambda i: (-len(solver._vars_now(i) & qvars), i))
    for i in ranked[:max_premises]:
        solver._premise_factors(i)
        premise = solver._premises[i]
        if not 2 <= len(premise.factors) <= max_factors:
            continue
        factors = [solver._factor_poly(premise, j) for j in range(len(premise.factors))]
        if any(not f for f in factors):
            continue
        residual, cancelled, read = {(): 1}, 0, set()
        for factor in factors:
            ranges = {
                v: (solver._domains[v].lo, solver._domains[v].hi)
                for v in P.variables_of(factor)
                if v in solver._domains
            }
            # A source factor may use an inverse radix or another large field
            # coefficient. Nonzero scalar normalization preserves its zeros
            # while exposing a small integer lift such as a-b+256.
            scales = {1, *(pow(c, -1, solver.p) for c in factor.values())}
            nonzero = False
            for scale in sorted(scales)[:16]:
                normalized = P.scale(factor, scale, solver.p)
                interval = integer_interval(normalized, ranges, solver.p)
                if interval is not None and interval_excludes(*interval, 0, solver.p):
                    nonzero = True
                    break
            if nonzero:
                cancelled += 1
                read.update(P.variables_of(factor))
            else:
                residual = P.mul(residual, factor, solver.p, solver.max_terms)
        if not cancelled or P.is_constant(tuple(residual.items())):
            continue
        quotient = exact_quotient(
            dict(key), residual, solver.p, Limits(terms=solver.max_terms)
        )
        if quotient is not None:
            return CancellationProof(i, tuple(sorted(read)))
    return None
