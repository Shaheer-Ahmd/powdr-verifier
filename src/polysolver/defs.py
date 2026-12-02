"""Definitions ``x := t`` for variables that are not declared.

A ``Defs`` is built and validated by ``PolySolver.make_defs`` (checks D1-D3).
A right-hand side is a polynomial, a ``Quotient`` of two, a ``Cond``, or
``Opaque``. A ``Quotient(n, d)`` is the ``Cond`` (d, 0, n * inv(d)), and is
stored as one, with inv(d) an inverse atom (poly.py); if d is a constant,
it is a polynomial instead. It caches the expansion of each right-hand side.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any


class InvalidDefs(ValueError):
    """A definition breaks D1 (fresh) or D2 (flat)."""


@dataclass(frozen=True)
class Opaque:
    """A right-hand side we never look inside, e.g. a function no rule can read."""

    content: Any


@dataclass(frozen=True)
class Quotient:
    """``n / d`` if ``d != 0``, else 0: the Cond (d, 0, n * inv(d)).

    ``n`` and ``d`` are expressions over declared variables, like any other
    right-hand side.
    """

    n: Any
    d: Any


@dataclass(frozen=True)
class Cond:
    """``z`` if ``g = 0``, else ``nz``. Rule I reads it.

    ``g`` is an expression over declared variables. ``z`` and ``nz`` are
    right-hand sides themselves: an expression, a ``Quotient`` or a ``Cond``.
    """

    g: Any
    z: Any
    nz: Any


@dataclass(frozen=True, eq=False)
class Expanded:
    """A branch already expanded: a Poly, or None if it was too big.

    Made by make_defs only, for a Quotient's branch n * inv(d): the inverse
    atom is not a declared variable, so the branch has no written form.
    """

    poly: Any


@dataclass(frozen=True)
class Defs:
    """Validated definitions; only valid with the solver that made them."""

    polys: dict = field(default_factory=dict)  # Var -> Poly, or None if too big
    opaque: frozenset = frozenset()  # Vars defined as Opaque
    owner: int = 0  # id() of the solver's VarTable
    # Var -> (g as a Poly, or None if too big; z; nz) for a Cond, a Quotient
    # among them. The branches stay as written (or Expanded), so rule I can
    # define the variable as either one.
    conds: dict = field(default_factory=dict)

    def defines(self, v: int) -> bool:
        return v in self.polys or v in self.opaque or v in self.conds


NO_DEFS = Defs()
