"""Bounded linear spans of polynomials over F_p, with exact certificates.

Monomials are independent coordinates here, including nonlinear ones. This
module combines input rows only by field constants; it never multiplies a
row by a variable. A successful ``solve(q)`` returns coefficients whose
combination of the original rows is exactly q. Resource limits only discard
rows or return None, so they cannot manufacture a proof.
"""

from __future__ import annotations

from dataclasses import dataclass

from . import poly as P


class _Limit(Exception):
    pass


@dataclass(frozen=True)
class Limits:
    rows: int = 32
    terms: int = 4096
    operations: int = 100_000


class Span:
    """Sparse Gaussian elimination with a coefficient certificate per row.

    ``row_id`` is an arbitrary stable integer naming one input polynomial.
    Rows and certificate coefficients are reduced modulo p. The caller supplies
    prime p, just as for the polynomial operations.
    """

    def __init__(self, p: int, limits: Limits | None = None):
        self.p, self.limits = p, limits or Limits()
        # pivot -> (normalized polynomial, its input-row coefficients)
        self._basis: dict[P.Mono, tuple[P.Poly, dict[int, int]]] = {}
        self._inputs: dict[int, P.Poly] = {}
        self._terms = 0
        self._operations = 0
        self.capped = False

    def _spend(self, n: int) -> None:
        self._operations += n
        if self._operations > self.limits.operations:
            self.capped = True
            raise _Limit

    def add(self, row_id: int, polynomial: P.Poly) -> bool:
        """Add one row; False if a limit prevents it. Previous rows stay valid."""
        if row_id in self._inputs:
            raise ValueError(f"duplicate row id: {row_id}")
        if len(self._inputs) >= self.limits.rows:
            self.capped = True
            return False
        row = P.scale(polynomial, 1, self.p)
        certificate = {row_id: 1}
        try:
            while row:
                pivot = min(row, key=P._order)
                if pivot not in self._basis:
                    inv = pow(row[pivot], self.p - 2, self.p)
                    row, certificate = (
                        P.scale(row, inv, self.p),
                        {i: c * inv % self.p for i, c in certificate.items()},
                    )
                    size = len(row) + len(certificate)
                    if self._terms + size > self.limits.terms:
                        self.capped = True
                        return False
                    self._basis[pivot] = row, certificate
                    self._terms += size
                    break
                other, proof = self._basis[pivot]
                coefficient = row[pivot]
                self._spend(len(other) + len(proof))
                row = P.add(row, other, self.p, -coefficient)
                certificate = _combine(certificate, proof, -coefficient, self.p)
                if len(row) + len(certificate) > self.limits.terms:
                    self.capped = True
                    return False
        except _Limit:
            return False
        self._inputs[row_id] = P.scale(polynomial, 1, self.p)
        return True

    def solve(self, polynomial: P.Poly) -> tuple[tuple[int, int], ...] | None:
        """Coefficients making exactly ``polynomial``, or None if not found.

        The returned certificate is rechecked against the original rows;
        a reduction bug therefore cannot turn a non-combination into success.
        """
        row = P.scale(polynomial, 1, self.p)
        proof: dict[int, int] = {}
        operations = 0
        while row:
            pivot = min(row, key=P._order)
            if pivot not in self._basis:
                return None
            other, certificate = self._basis[pivot]
            operations += len(other) + len(certificate)
            if operations > self.limits.operations:
                return None
            coefficient = row[pivot]
            row = P.add(row, other, self.p, -coefficient)
            proof = _combine(proof, certificate, coefficient, self.p)
            if len(row) + len(proof) > self.limits.terms:
                return None
        certificate = tuple(sorted(proof.items()))
        return (
            certificate
            if verify(polynomial, certificate, self._inputs, self.p)
            else None
        )


def _combine(a: dict, b: dict, scale: int, p: int) -> dict:
    out = dict(a)
    for i, coefficient in b.items():
        value = (out.get(i, 0) + scale * coefficient) % p
        if value:
            out[i] = value
        else:
            out.pop(i, None)
    return out


def verify(
    target: P.Poly,
    certificate: tuple[tuple[int, int], ...],
    rows: dict[int, P.Poly],
    p: int,
) -> bool:
    """Check the exact identity q = sum coefficient_i * input_i over F_p."""
    combined: P.Poly = {}
    for row_id, coefficient in certificate:
        if row_id not in rows:
            return False
        combined = P.add(combined, rows[row_id], p, coefficient)
    return combined == P.scale(target, 1, p)
