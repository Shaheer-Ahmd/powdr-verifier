"""Small parameter cases and exact roots of one bounded data variable.

Only proved finite parameter sets are enumerated. A written source product
has no zero divisors, so after fixing its parameters every model either
has a zero constant factor or sets its one remaining variable to a linear
factor's root. Bounds filter canonical field roots, without enumerating
that variable's range. Unsupported factors and resource caps decline.
"""

from __future__ import annotations

from dataclasses import dataclass

from . import poly as P
from .finite_query import reduce_parameters


@dataclass(frozen=True)
class RootCasesProof:
    premises: tuple[int, ...]
    domains: tuple[int, ...]
    parameter_fits: int
    feasible_roots: int


def bounded_root_cases(solver, key, *, max_premises=64, max_factors=8, max_cases=128):
    if min(max_premises, max_factors, max_cases) <= 0 or not key:
        return None
    query = dict(key)
    qvars = P.key_vars(key)
    if len(qvars) > 3 or any(P.degree(m) > 1 for m in query):
        return None
    ids = {i for v in qvars for i in solver._coi_premise_ids(v)[:128]}
    ranked = sorted(ids, key=lambda i: (-len(solver._vars_now(i) & qvars), i))
    for i in ranked[:max_premises]:
        solver._premise_factors(i)
        premise = solver._premises[i]
        if not 2 <= len(premise.factors) <= max_factors:
            continue
        factors = [solver._factor_poly(premise, j) for j in range(len(premise.factors))]
        if any(f is None for f in factors):
            continue
        read = set(qvars).union(*(P.variables_of(f) for f in factors))
        parameters = {v for v in read if solver._finite(v)}
        wide = read - parameters
        if len(wide) != 1:
            continue
        variable = next(iter(wide))
        lin = ((variable, 1),)
        context = solver._finite_context(parameters, max_cases=max_cases)
        if context is None:
            continue
        domains, coupling, fits = context
        if fits.capped or not fits.values:
            continue
        # Coupled parameters are finite too and have already been included
        # in every fit. They do not introduce another data variable.
        feasible, valid = 0, True
        domain = solver._domains.get(variable)
        for values in fits.values:
            assignment = dict(zip(fits.variables, values, strict=True))
            reduced_query = reduce_parameters(query, assignment, solver.p)
            roots, unrestricted = set(), False
            for factor in factors:
                reduced = reduce_parameters(factor, assignment, solver.p)
                if not reduced:
                    unrestricted = True
                    break
                if reduced.keys() <= {()}:
                    continue
                if not reduced.keys() <= {(), lin} or not reduced.get(lin):
                    valid = False
                    break
                roots.add(
                    -reduced.get((), 0) * pow(reduced[lin], -1, solver.p) % solver.p
                )
            if not valid:
                break
            if unrestricted:
                # This parameter fit imposes no restriction on the data.
                if reduced_query:
                    valid = False
                    break
                feasible += 1
                continue
            for root in roots:
                if domain is not None and not (
                    domain.lo <= root <= domain.hi
                    and (domain.values is None or root in domain.values)
                ):
                    continue
                feasible += 1
                if reduce_parameters(reduced_query, {variable: root}, solver.p):
                    valid = False
                    break
            if not valid:
                break
        # Avoid using an empty fragment as a proof of arbitrary goals.
        if valid and feasible:
            used_domains = set(domains)
            if domain is not None:
                used_domains.add(variable)
            return RootCasesProof(
                tuple(sorted({i, *coupling})),
                tuple(sorted(used_domains)),
                len(fits.values),
                feasible,
            )
    return None
