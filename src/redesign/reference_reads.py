"""Compile certified interior read facts from the reference memory alone.

The memory kernel is also useful when an optimizer keeps every interaction:
its forced interior tuples are reference consequences, not removal-specific
assumptions. This wrapper exposes already checked source normalizations to
the shape extractor. Every replacement is proved through PolySolver; source
timestamps and polynomial constraints retain their original syntax.
"""

from __future__ import annotations

import hashlib
import json
from collections import defaultdict
from dataclasses import dataclass, field

from src.polysolver import Expr, Implied, PolySolver, poly, variables
from src.polysolver.witness import _expr

from .circuit import MEMORY_BUS, Circuit
from .memory_interface import (
    MEMORY_CHAIN,
    InteriorPair,
    MemoryIssue,
    MemoryProof,
    memory_rows,
    plan_memory,
)


@dataclass(frozen=True)
class SourceNormalization:
    location: str
    expression: Expr
    value: int
    proof: Implied


@dataclass
class ReferenceReads:
    facts: list[tuple[Expr, str]] = field(default_factory=list)
    pairs: list[InteriorPair] = field(default_factory=list)
    issues: list[MemoryIssue] = field(default_factory=list)
    proofs: list[MemoryProof] = field(default_factory=list)
    assumptions: set[str] = field(default_factory=set)
    normalizations: list[SourceNormalization] = field(default_factory=list)
    solved_equations: list[tuple[Expr, tuple[str, ...]]] = field(default_factory=list)
    range_changes: int = 0


def _source_constant(solver, expression, location, evidence, candidates=()):
    key = solver.normal_form(expression)
    value = (
        0
        if key == ()
        else key[0][1]
        if key is not None and len(key) == 1 and key[0][0] == ()
        else None
    )
    for proposal in (value,) if value is not None else candidates:
        proof = solver.implies_equal(expression, proposal)
        if isinstance(proof, Implied):
            if expression != proposal:
                evidence.append(
                    SourceNormalization(location, expression, proposal, proof)
                )
            return proposal
    return expression


def _source_view(solver, reference):
    """A checked equivalent presentation used only to propose kernel facts."""
    evidence, buses, relevant = [], [], set()
    for ordinal, row in enumerate(reference.bus_interactions):
        mult = _source_constant(
            solver,
            row["mult"],
            f"b{ordinal}:mult",
            evidence,
            (0, 1, solver.p - 1) if row["id"] == MEMORY_BUS else (),
        )
        args = list(row["args"])
        relevant.update(variables(row["mult"]))
        if row["id"] == MEMORY_BUS and len(args) == 7:
            relevant.update(
                variables(args[0]) | variables(args[1]) | variables(args[-1])
            )
            args[0] = _source_constant(
                solver, args[0], f"b{ordinal}:a0", evidence, (1, 2)
            )
            if args[0] == 1:
                args[1] = _source_constant(solver, args[1], f"b{ordinal}:a1", evidence)
        buses.append({**row, "mult": mult, "args": args})
    equations = []
    for variable, polynomial in sorted(solver._solved.items()):
        name = solver.table.name(variable)
        if name not in reference.columns:
            continue
        # Constant pins reveal active gates. Small affine memory/clock aliases
        # expose checked source chains without expanding arbitrary data logic.
        if any(m for m in polynomial) and (
            name not in relevant
            or len(polynomial) > 16
            or any(poly.degree(m) > 1 for m in polynomial)
        ):
            continue
        rhs = _expr(polynomial, solver.table)
        if not variables(rhs) <= reference.columns:
            continue
        equation = [name, "-", rhs]
        proof = solver.implies(equation)
        if isinstance(proof, Implied):
            support = tuple(
                sorted(
                    set(solver._solved_tag.get(variable, ()))
                    | set(proof.premises)
                    | set(proof.solved)
                )
            )
            equations.append((equation, support))
    view = Circuit(
        reference.label,
        [*reference.constraints, *(e for e, _ in equations)],
        buses,
        reference.derived,
        reference.columns,
        reference.tuple_tables,
        reference.tuple_table_errors,
    )
    return view, evidence, equations


def compile_reference_reads(
    solver: PolySolver,
    reference: Circuit,
    *,
    allow_timestamp_bounds: bool = True,
    use_ranges: bool = True,
    max_symbolic_rows: int = 128,
) -> ReferenceReads:
    """Return all certified source interior tuples, retaining independent groups.

    No candidate circuit, proposed data value, or candidate constraint is read.
    Facts are returned for the caller's monotone fixed point, not installed as
    assumptions here. The kernel may install its explicitly named timestamp
    seed contract; every such assumption is reported in the result.
    """
    if not memory_rows(reference):
        return ReferenceReads()
    view, normalizations, equations = _source_view(solver, reference)
    byte_ranges, byte_changes = False, 0
    if use_ranges:
        # The same explicit MEMORY_RECV_BYTES contract used by byte_ranges
        # in the adapter, now after proving a formerly gated receive active.
        # This requires its original source multiplicity, never its data.
        for ordinal, (original, row) in enumerate(
            zip(memory_rows(reference), memory_rows(view), strict=True)
        ):
            if row["mult"] != solver.p - 1 or len(row["args"]) != 7:
                continue
            role = solver.implies_equal(original["mult"], solver.p - 1)
            if not isinstance(role, Implied):
                continue
            support = tuple(
                sorted(
                    {*role.premises, *role.solved, *(f"range {r}" for r in role.ranges)}
                )
            )
            for slot, expression in enumerate(original["args"][2:6], 2):
                if not isinstance(expression, str):
                    continue
                variable = solver.table.var(expression)
                old = solver._domains.get(variable)
                before = (old.lo, old.hi) if old is not None else None
                tag = f"{reference.label}:MEMORY_RECV_BYTES:m{ordinal}:a{slot}"
                if support:
                    tag += " under " + ",".join(support)
                solver.add_range(expression, 0, 255, tag)
                now = solver._domains.get(variable)
                byte_changes += (now.lo, now.hi) != before
                byte_ranges = True
        if byte_changes:
            solver.propagate()
    empty = Circuit(reference.label + ":no-target", [], [])
    groups, unknown_space = defaultdict(list), []
    view_rows = memory_rows(view)
    for ordinal, row in enumerate(view_rows):
        if row["mult"] == 0:
            continue
        args = row.get("args", ())
        if not args or not isinstance(args[0], int):
            unknown_space.append(ordinal)
        else:
            groups[args[0] % solver.p].append(ordinal)
    pairs, issues, kernel_proofs, assumptions = [], [], [], set()
    if unknown_space:
        # An unresolved space could alias any proved space. Dropping those
        # rows would invent a no-alias assumption, so decline this invocation.
        issues.append(
            MemoryIssue(
                "reference-address-space",
                "active source rows have unresolved address spaces",
                tuple(unknown_space),
            )
        )
    else:
        for space, ordinals in sorted(groups.items()):
            symbolic = any(variables(view_rows[o]["args"][1]) for o in ordinals)
            if symbolic and len(ordinals) > max_symbolic_rows:
                issues.append(
                    MemoryIssue(
                        "reference-alias-budget",
                        f"AS{space}: {len(ordinals)} active rows exceed the symbolic reference budget {max_symbolic_rows}",
                        tuple(ordinals),
                    )
                )
                continue
            selected = set(ordinals)
            memory_ordinal, buses = 0, []
            for row in view.bus_interactions:
                if row["id"] != MEMORY_BUS:
                    buses.append(row)
                else:
                    if memory_ordinal in selected:
                        buses.append(row)
                    memory_ordinal += 1
            local = Circuit(
                view.label,
                view.constraints,
                buses,
                view.derived,
                view.columns,
                view.tuple_tables,
                view.tuple_table_errors,
            )
            plan = plan_memory(
                local,
                empty,
                solver,
                allow_timestamp_bounds=allow_timestamp_bounds,
                certify_all=True,
            )
            pairs.extend(
                InteriorPair(ordinals[p.send], ordinals[p.recv], p.address_space, p.key)
                for p in plan.interior_pairs
            )
            issues.extend(
                MemoryIssue(
                    i.code,
                    f"AS{space}: {i.message}",
                    tuple(ordinals[o] for o in i.ordinals),
                )
                for i in plan.issues
            )
            kernel_proofs.extend(plan.proofs)
            assumptions.update(plan.assumptions)
            kernel_proofs.append(
                MemoryProof(
                    "reference-space", f"AS{space}: local ordinals map to {ordinals}"
                )
            )
    # Extractor source indices for appended equations refer to this checked
    # presentation, not to original circuit constraints. Resolve those names
    # back to their actual source support before exposing the certificate.
    aliases = {
        f"{reference.label}:c{len(reference.constraints) + i}": support
        for i, (_, support) in enumerate(equations)
    }
    proofs = [
        MemoryProof(
            p.kind,
            p.statement,
            tuple(
                sorted(
                    {source for tag in p.support for source in aliases.get(tag, (tag,))}
                )
            ),
            p.integer_window,
        )
        for p in kernel_proofs
    ]
    support = {tag for _, tags in equations for tag in tags}
    presentation = []
    for item in normalizations:
        tags = {
            *item.proof.premises,
            *item.proof.solved,
            *(f"range {name}" for name in item.proof.ranges),
        }
        support.update(tags)
        presentation.append([item.location, item.expression, item.value, sorted(tags)])
    presentation.extend([[expression, list(tags)] for expression, tags in equations])
    digest = hashlib.sha256(
        json.dumps(presentation, sort_keys=True).encode()
    ).hexdigest()[:16]
    evidence = f"{reference.label}:checked-source-presentation:{digest}"
    proofs.append(
        MemoryProof("checked-source-presentation", evidence, tuple(sorted(support)))
    )
    out = ReferenceReads(
        pairs=pairs,
        issues=issues,
        proofs=proofs,
        assumptions=assumptions,
        normalizations=normalizations,
        solved_equations=equations,
        range_changes=byte_changes,
    )
    # Emit the ORIGINAL source tuples. Shape normalization cannot turn an
    # address/data/timestamp mismatch into an unchecked polynomial premise.
    rows = memory_rows(reference)
    for pair in out.pairs:
        send, recv = rows[pair.send], rows[pair.recv]
        for slot, (left, right) in enumerate(
            zip(send["args"], recv["args"], strict=True)
        ):
            out.facts.append(
                (
                    [left, "-", right],
                    f"{reference.label}:reference-read:s{pair.send}:r{pair.recv}:a{slot} under {evidence}",
                )
            )
    if out.facts:
        out.assumptions.add(MEMORY_CHAIN)
    if byte_ranges:
        out.assumptions.add(
            "MEMORY_RECV_BYTES: proved-active reference receive data are bytes"
        )
    return out
