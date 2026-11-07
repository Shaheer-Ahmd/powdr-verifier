"""Bounded exact division of multivariate polynomials, with a product check.

This proves only that dividend = quotient * divisor as a polynomial over
F_p. It performs no root finding and uses no circuit or lookup semantics.
A successful result is checked again by independent polynomial multiplication.
"""

from __future__ import annotations

from dataclasses import dataclass

from . import poly as P


@dataclass(frozen=True)
class Limits:
    steps: int = 128
    terms: int = P.MAX_TERMS
    operations: int = 65_536


def exact_quotient(
    dividend: P.Poly, divisor: P.Poly, p: int, limits: Limits | None = None
) -> P.Poly | None:
    """Return h only after checking dividend = h*divisor; None on a cap/remainder.

    A dense graded lexicographic monomial order is multiplicative. The
    zero-key presentation order is not used: ordering sparse exponent tuples
    lexicographically can reverse after multiplying both by one monomial.
    """
    limits = limits or Limits()
    target = {m: c % p for m, c in dividend.items() if c % p}
    factor = {m: c % p for m, c in divisor.items() if c % p}
    if not factor or max(len(target), len(factor)) > limits.terms:
        return None
    if not target:
        return {}
    names = sorted(P.variables_of(target) | P.variables_of(factor))
    order_cache = {}

    def order(m):
        if m not in order_cache:
            powers = dict(m)
            order_cache[m] = P.degree(m), tuple(powers.get(v, 0) for v in names)
        return order_cache[m]

    lead = max(factor, key=order)
    inverse = pow(factor[lead], -1, p)
    remainder, quotient = dict(target), {}
    operations = 0
    try:
        for _ in range(limits.steps):
            if not remainder:
                break
            top = max(remainder, key=order)
            powers = dict(top)
            for v, power in lead:
                powers[v] = powers.get(v, 0) - power
                if powers[v] < 0:
                    return None
            monomial = tuple((v, power) for v, power in sorted(powers.items()) if power)
            coefficient = remainder[top] * inverse % p
            quotient = P.add(quotient, {monomial: coefficient}, p)
            operations += len(factor) + len(remainder)
            if operations > limits.operations or len(quotient) > limits.terms:
                return None
            product = P.mul({monomial: coefficient}, factor, p, limits.terms)
            remainder = P.add(remainder, product, p, -1)
            if len(remainder) > limits.terms:
                return None
        if remainder or operations + len(quotient) * len(factor) > limits.operations:
            return None
        # This is the trusted certificate check. Search/order/budget choices
        # can cause a missed proof; they cannot make a false product pass.
        if P.mul(quotient, factor, p, limits.terms) != target:
            return None
    except P.ExpansionLimit:
        return None
    return quotient
