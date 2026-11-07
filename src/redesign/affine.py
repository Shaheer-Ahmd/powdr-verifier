"""Propose checked affine aliases for the interface's equality closure.

Every proposal is checked by PolySolver. Reading a shape is untrusted: a
bad alias or a budget limit can only cost completeness. This module has no
bus-specific rule; callers supply polynomial premises with provenance tags.
"""

from __future__ import annotations

from collections.abc import Iterable

from src.polysolver import Expr, PolySolver, poly
from src.polysolver.witness import _expr


def close_affine_equalities(
    solver: PolySolver,
    premises: Iterable[tuple[Expr, str]],
    max_equations: int = 20_000,
) -> int:
    """Check one batch of aliases from equations with at most two columns.

    Largest variable name points to smaller ones, so proposal orientation is
    deterministic. Already solved variables disappear from normal forms;
    add_solved_all handles dependencies within this batch. The caller's
    powdr hint log/counters are kept separate from these proof aliases.
    """
    proposals = []
    for expression, tag in premises:
        if len(proposals) >= max_equations:
            break
        key = solver.normal_form(expression)
        if not key or any(poly.degree(m) > 1 for m, _ in key):
            continue
        polynomial = dict(key)
        monomials = [m for m in polynomial if m]
        if not 1 <= len(monomials) <= 2:
            continue
        pivot = max(monomials, key=lambda m: solver.table.name(m[0][0]))
        coefficient = polynomial.pop(pivot)
        rhs = poly.scale(polynomial, -pow(coefficient, -1, solver.p), solver.p)
        name = solver.table.name(pivot[0][0])
        proposals.append((name, _expr(rhs, solver.table), f"affine:{tag}:{name}"))
    before = len(solver._solved)
    if proposals:
        counters = (
            "solved_accepted",
            "solved_agreed",
            "solved_rejected",
            "solved_rechecks",
            "solved_on_retry",
        )
        saved = {name: getattr(solver, name) for name in counters}
        solver.add_solved_all(proposals)
        for name, value in saved.items():
            setattr(solver, name, value)
    return len(solver._solved) - before
