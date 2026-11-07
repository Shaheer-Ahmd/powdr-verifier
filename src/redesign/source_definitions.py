"""Expose explicit nonlinear source definitions through checked aliases.

This circuit-side client knows only polynomial equations and source variable
domains. A query about a computed output may hide finite input parameters;
checking its written definition first makes those parameters visible to the
existing polynomial proof rules. No proposed equation becomes a premise.
"""

from __future__ import annotations

from collections import Counter

from src.polysolver import poly, variables


def check_source_definitions(
    solver,
    tagged_premises,
    *,
    max_proposals=32,
    max_rhs_terms=64,
    max_degree=4,
):
    """Return the number of new checked source aliases.

    A source polynomial must have exactly one eligible output: its variable
    occurs only as one degree-one monomial with a constant coefficient. Small
    finite-domain variables stay parameters, and affine equations belong to
    the separate equality closure. Ambiguity and resource caps lose proof
    power only. The ordinary add_solved_all checks every proposed definition;
    its complete proof ledger is retained, apart from powdr hint counters.
    """
    from src.polysolver.witness import _expr

    if max_proposals <= 0 or max_rhs_terms <= 0 or max_degree < 2:
        return 0
    proposals, proposed = [], set()
    declared = set(solver.declared)
    for expression, tag in tagged_premises:
        if len(proposals) >= max_proposals:
            break
        if any(
            solver.table.var(name) not in declared for name in variables(expression)
        ):
            continue
        try:
            polynomial = poly.expand(
                expression, solver._as_written, solver.p, max_rhs_terms + 1
            )
        except poly.ExpansionLimit:
            continue
        degree = max((poly.degree(m) for m in polynomial), default=0)
        if not 2 <= degree <= max_degree:
            continue
        occurrences = Counter(v for monomial in polynomial for v, _ in monomial)
        eligible = []
        for monomial, coefficient in polynomial.items():
            if len(monomial) != 1 or monomial[0][1] != 1:
                continue
            variable = monomial[0][0]
            if (
                occurrences[variable] != 1
                or variable in solver._solved
                or variable in proposed
            ):
                continue
            domain = solver._domains.get(variable)
            if domain is not None and (
                domain.hi - domain.lo <= 3
                or (domain.values is not None and len(domain.values) <= 4)
            ):
                continue
            eligible.append((variable, monomial, coefficient))
        if len(eligible) != 1:
            continue
        variable, pivot, coefficient = eligible[0]
        rest = {m: c for m, c in polynomial.items() if m != pivot}
        if len(rest) > max_rhs_terms:
            continue
        rhs = poly.scale(rest, -pow(coefficient, -1, solver.p), solver.p)
        name = solver.table.name(variable)
        proposals.append(
            (name, _expr(rhs, solver.table), f"source-definition:{tag}:{name}")
        )
        proposed.add(variable)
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
