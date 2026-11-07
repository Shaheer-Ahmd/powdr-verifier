"""Propose checked affine aliases for the interface's equality closure.

Every proposal is checked by PolySolver. Reading a shape is untrusted: a
bad alias or a budget limit can only cost completeness. This module has no
bus-specific rule; callers supply polynomial premises with provenance tags.
"""

from __future__ import annotations

from collections.abc import Iterable

from src.polysolver import Expr, PolySolver, poly
from src.polysolver.nonzero_factor import cancel_nonzero_factors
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


def close_factor_equalities(
    solver: PolySolver, *, max_equations: int = 8192, max_rounds: int = 4
) -> int:
    """Propose small affine factors of rewritten finite-domain constraints.

    Substituting an already checked definition for a finite-valued variable
    preserves its source polynomial constraint, but may hide a useful affine
    equality. For example a Boolean carry replaced by (a-b)/256 still has its
    original product=0 premise. Independently proved byte bounds can make one
    factor nonzero, and the generic cancellation rule then checks the other
    factor's zero proposal. Further rounds expose the next arithmetic limb.

    Written source products are screened for factors with at most two affine
    variables. Cancellation first supplies a cheap exact certificate; ordinary
    add_solved_all then checks the proposed equation again. This avoids running
    expensive unsuccessful queries for the alternative nonzero product roots.
    """
    if min(max_equations, max_rounds) <= 0:
        return 0
    candidates = [
        i
        for i, premise in enumerate(solver._premises)
        if isinstance(premise.expr, list)
        and len(premise.expr) == 3
        and premise.expr[1] == "*"
    ]
    initial, spent = len(solver._solved), 0
    for _ in range(max_rounds):
        proposals = []
        seen = set()
        seen_factors = set()
        for i in candidates:
            solver._premise_factors(i)
            premise = solver._premises[i]
            if not 2 <= len(premise.factors) <= 8:
                continue
            for j in range(len(premise.factors)):
                try:
                    factor = solver._factor_poly(premise, j)
                except poly.ExpansionLimit:
                    continue
                if not factor or any(poly.degree(m) > 1 for m in factor):
                    continue
                monomials = [m for m in factor if m]
                if not 1 <= len(monomials) <= 2:
                    continue
                key = poly.zkey(factor, solver.p)
                if key in seen_factors:
                    continue
                seen_factors.add(key)
                try:
                    cancellation = cancel_nonzero_factors(solver, key)
                except poly.ExpansionLimit:
                    cancellation = None
                if cancellation is None:
                    continue
                pivot = max(monomials, key=lambda m: solver.table.name(m[0][0]))
                polynomial = dict(factor)
                coefficient = polynomial.pop(pivot)
                rhs = poly.scale(polynomial, -pow(coefficient, -1, solver.p), solver.p)
                name = solver.table.name(pivot[0][0])
                signature = name, tuple(sorted(rhs.items()))
                if signature in seen:
                    continue
                seen.add(signature)
                proposals.append(
                    (name, _expr(rhs, solver.table), f"factor:{premise.tag}:{j}:{name}")
                )
                spent += 1
                if spent >= max_equations:
                    break
            if spent >= max_equations:
                break
        if not proposals:
            break
        counters = (
            "solved_accepted",
            "solved_agreed",
            "solved_rejected",
            "solved_rechecks",
            "solved_on_retry",
        )
        saved = {name: getattr(solver, name) for name in counters}
        before = len(solver._solved)
        solver.add_solved_all(proposals)
        for name, value in saved.items():
            setattr(solver, name, value)
        if len(solver._solved) == before or spent >= max_equations:
            break
    return len(solver._solved) - initial
