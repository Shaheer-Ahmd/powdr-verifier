"""Bounded symbolic branches with trusted conditional integer ranges.

Every reference model restricts to one finite-parameter fit. In each fit we
use only its reference polynomial premises, inherited proved domains, and
conditional ranges whose gate reduces to a nonzero constant. Unrestricted
data remain symbolic. A small independent BoundPolySolver proves the query;
an impossible branch needs an exact polynomial-span or interval certificate.
Entirely inconsistent contexts are deliberately unused.

This module has no table, bus, or circuit interpretation. The caller owns
the validity of conditional range premises, just as for ordinary ranges.
"""

from __future__ import annotations

from dataclasses import dataclass

from . import poly as P
from .expr import Expr
from .finite_query import reduce_parameters
from .linear import Limits, Span
from .table import VarTable
from .uniqueness import integer_interval, interval_excludes
from .witness import _expr


@dataclass(frozen=True)
class ConditionalRange:
    expression: Expr
    gate: Expr
    lo: int
    hi: int
    tag: str


@dataclass(frozen=True)
class ConditionalProof:
    premises: tuple[int, ...]
    domains: tuple[int, ...]
    conditions: tuple[int, ...]
    fits: int
    excluded: int


def _contradiction(local):
    """A checked certificate that this local reference fragment has no model."""
    rows = []
    ranges = {v: (d.lo, d.hi) for v, d in local._domains.items()}
    for i in range(len(local._premises)):
        key = local._premise_key(i)
        if key is None:
            continue
        polynomial = dict(key)
        if polynomial:
            interval = integer_interval(polynomial, ranges, local.p)
            if interval is not None and interval_excludes(*interval, 0, local.p):
                return True
            rows.append((i, polynomial))
    span = Span(local.p, Limits(rows=128, terms=4096, operations=100_000))
    for i, row in rows:
        if not span.add(i, row):
            break
    return span.solve({(): 1}) is not None


def conditional_range_proof(
    solver, key, *, max_branches=64, max_rows=128, max_conditions=32
):
    """Prove q in every finite fit, or return None on any unknown/capped fit.

    Syntax/index selection is only a bounded proposal screen. A dropped
    premise, conditional range, or data correlation can lose a proof only.
    Each accepted local proof is checked by the ordinary polynomial rules.
    """
    from .bounds import BoundPolySolver
    from .solver import Implied

    q = dict(key)
    if not q or P.is_constant(key) or min(max_branches, max_rows, max_conditions) <= 0:
        return None
    qvars = P.variables_of(q)
    seeds = {v for v in qvars if solver._finite(v)}
    if not seeds:
        return None
    context = solver._finite_context(seeds)
    if context is None:
        return None
    domains, coupling, fits = context
    ids = {i for v in qvars | domains.keys() for i in solver._coi_premise_ids(v)}
    ranked = sorted(ids, key=lambda i: (-len(solver._vars_now(i) & qvars), i))[
        :max_rows
    ]
    source = {i: dict(k) for i in ranked if (k := solver._premise_key(i)) is not None}
    cone = qvars | set().union(*(P.variables_of(p) for p in source.values()))
    conditions = []
    condition_ids = set()
    for v in cone | domains.keys():
        condition_ids.update(solver._conditional_by_var.get(v, ()))
        for original in solver._occurs_in.get(v, ()):
            condition_ids.update(solver._conditional_by_var.get(original, ()))
    # A small indexed proposal list; never scan the whole reference circuit.
    for i in sorted(condition_ids)[:128]:
        fact = solver._conditional_ranges[i]
        value, gate = solver.normal_form(fact.expression), solver.normal_form(fact.gate)
        if value is None or gate is None:
            continue
        if not (P.key_vars(value) & cone or P.key_vars(gate) & domains.keys()):
            continue
        conditions.append((i, dict(value), dict(gate)))
        seeds.update(v for v in P.key_vars(gate) if solver._finite(v))
        if len(conditions) >= max_conditions:
            break
    if not conditions:
        return None
    # Gate parameters may extend the original query's finite component.
    context = solver._finite_context(seeds)
    if context is None:
        return None
    domains, coupling, fits = context
    if fits.capped or not fits.values or len(fits.values) > max_branches:
        return None
    used_conditions, proved, excluded = set(), 0, 0
    read_domains = set(domains)
    for values in fits.values:
        assignment = dict(zip(fits.variables, values))
        target = reduce_parameters(q, assignment, solver.p)
        rows = [
            (i, reduce_parameters(p, assignment, solver.p)) for i, p in source.items()
        ]
        active = []
        for i, value, gate in conditions:
            reduced_gate = reduce_parameters(gate, assignment, solver.p)
            if reduced_gate and reduced_gate.keys() == {()}:
                active.append((i, reduce_parameters(value, assignment, solver.p)))
                used_conditions.add(i)
        variables = set().union(
            P.variables_of(target),
            *(P.variables_of(p) for _, p in rows),
            *(P.variables_of(p) for _, p in active),
        )
        read_domains.update(v for v in variables if v in solver._domains)
        names = {solver.table.name(v) for v in variables}
        proxies = {}
        for i, _ in active:
            name = f"__conditional_range_{i}"
            while name in names:
                name += "_"
            names.add(name)
            proxies[i] = name
        # A fresh table and independent state prevent branch cache/domain leaks.
        local = BoundPolySolver(
            VarTable(),
            names,
            p=solver.p,
            max_terms=solver.max_terms,
            constants=True,
            case_split=False,
            finite_queries=False,
            affine_uniqueness=False,
        )
        for v in variables:
            if (domain := solver._domains.get(v)) is not None:
                local.add_range(
                    solver.table.name(v), domain.lo, domain.hi, "inherited domain"
                )
        for i, polynomial in rows:
            local.add_premise(_expr(polynomial, solver.table), f"reference premise {i}")
        for i, polynomial in active:
            fact = solver._conditional_ranges[i]
            name = proxies[i]
            local.add_premise(
                [_expr(polynomial, solver.table), "-", name], f"conditional {i}"
            )
            local.add_range(name, fact.lo, fact.hi, f"conditional {i}")
        local.propagate()
        if _contradiction(local):
            excluded += 1
            continue
        if not isinstance(local.implies(_expr(target, solver.table)), Implied):
            return None
        proved += 1
    if not proved:
        return None
    return ConditionalProof(
        tuple(sorted(set(source) | set(coupling))),
        tuple(sorted(read_domains)),
        tuple(sorted(used_conditions)),
        len(fits.values),
        excluded,
    )
