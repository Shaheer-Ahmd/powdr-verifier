"""Symbolic polynomial reduction over a small finite set of parameter values.

Parameters have proved finite domains. All other polynomial variables stay
indeterminates; no values or bounds are guessed for them. Enumerating the
parameter assignments that satisfy a subset of the premises is complete
for that fragment. A query that reduces to the zero polynomial in every
fit therefore follows from the fragment, even when no parameter is fixed.

Empty fit sets are deliberately unused. A cap or a nonzero reduction means
only that this proof attempt did not succeed, never a whole-system model.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from itertools import product

from . import poly as P


@dataclass(frozen=True)
class Fits:
    values: tuple[tuple[int, ...], ...]
    variables: tuple[int, ...]
    cases: int
    capped: bool = False


def reduce_parameters(q: P.Poly, values: Mapping[int, int], p: int) -> P.Poly:
    """Substitute parameter constants and retain every other monomial symbolically."""
    out = {}
    for monomial, coefficient in q.items():
        remaining = []
        for variable, exponent in monomial:
            if variable in values:
                coefficient = coefficient * pow(values[variable], exponent, p) % p
            else:
                remaining.append((variable, exponent))
        key = tuple(remaining)
        coefficient = (out.get(key, 0) + coefficient) % p
        if coefficient:
            out[key] = coefficient
        else:
            out.pop(key, None)
    return out


def finite_fits(
    premises: Sequence[P.Poly],
    domains: Mapping[int, Sequence[int]],
    p: int,
    max_cases: int = 4096,
) -> Fits:
    """All fits of finite-only premises, or an explicit cap with no proof.

    Missing parameter domains are a caller error. Domains may overapproximate
    actual model values, which loses proofs only. Values are canonical field
    representatives; duplicate residues are harmless but removed.
    """
    if max_cases < 0:
        raise ValueError("max_cases must be nonnegative")
    variables = tuple(sorted(domains))
    choices = tuple(tuple(sorted({x % p for x in domains[v]})) for v in variables)
    for premise in premises:
        if not P.variables_of(premise) <= domains.keys():
            raise ValueError("a finite premise has a variable without a domain")
    size = 1
    for choice in choices:
        size *= len(choice)
    if size > max_cases:
        return Fits((), variables, 0, True)
    fits = []
    cases = 0
    for assignment in product(*choices):
        cases += 1
        values = dict(zip(variables, assignment))
        if all(not reduce_parameters(q, values, p) for q in premises):
            fits.append(assignment)
    return Fits(tuple(fits), variables, cases)


def identity_on_fits(q: P.Poly, fits: Fits, p: int) -> bool:
    """True only for a nonempty, uncapped fit set with every reduction zero."""
    return (
        bool(fits.values)
        and not fits.capped
        and all(
            not reduce_parameters(q, dict(zip(fits.variables, values)), p)
            for values in fits.values
        )
    )
