"""M5: reference contracts, certified memory removals and paired field goals.

This is the circuit client of PolySolver. Ordered execution links are the
legacy verifier's named local-trace model; certified memory read-from facts
come from the interface planner. Candidate equations are always goals. An
environment-supplied field may define a fresh candidate witness, but never
becomes an assumption on the reference store.
"""

from __future__ import annotations

from dataclasses import dataclass

from src.polysolver import Implied, PolySolver, VarTable, variables

from .adapter import _retry_rejected, reference_solver
from .affine import close_affine_equalities, close_factor_equalities
from .circuit import STATELESS_BUSES
from .execution_interface import checked_execution_aliases, compile_execution_context
from .mapping import completeness_mapping, soundness_mapping
from .memory_interface import memory_rows, plan_memory
from .reference_memory import add_zero_register_facts
from .reference_reads import compile_reference_reads
from .source_definitions import check_source_definitions
from .stateful import complete_mapping
from .sweep import Obligation, sweep
from .validity import active_selector


@dataclass
class Reference:
    solver: PolySolver
    execution: object
    assumptions: set[str]
    read_certificates: list


def _reference(
    table,
    ref,
    use_ranges,
    hints,
    constants,
    one_hot,
    case_split,
    selector=None,
    *,
    reference_ranges=(),
    rv32_zero_register=False,
):
    solver = reference_solver(
        table, ref, use_ranges, hints, constants, one_hot, case_split, selector
    )
    assumptions = set()
    for name, lo, hi in reference_ranges:
        if name not in ref.columns:
            raise ValueError(f"witness branch range is not a reference column: {name}")
        solver.add_range(name, lo, hi, f"CASE:recipe-witness:{name}:{lo}:{hi}")
    if reference_ranges:
        solver.propagate()
    close_affine_equalities(
        solver, [(e, f"{ref.label}:c{i}") for i, e in enumerate(ref.constraints)]
    )
    check_source_definitions(
        solver, [(e, f"{ref.label}:c{i}") for i, e in enumerate(ref.constraints)]
    )
    context = compile_execution_context(solver, ref, ordered_trace=True)
    if context.supported:
        for expr, tag in context.equations:
            solver.add_premise(expr, tag)
        solver.propagate()
        checked_execution_aliases(solver, ref)
        close_affine_equalities(
            solver, [(e, f"{ref.label}:c{i}") for i, e in enumerate(ref.constraints)]
        )
        if hints:
            _retry_rejected(solver, hints)
    activated, installed, read_certificates = set(), set(), []
    if rv32_zero_register:
        assumptions.add(
            "RV32 zero-register memory profile: AS1 cell 0 always contains zero"
        )
    # Each iteration only adds certified source facts. A bounded iteration cap
    # loses proof power, never soundness; unsupported chains remain untouched.
    for _ in range(8):
        zero = add_zero_register_facts(
            solver,
            ref,
            activated,
            assume_rv32_zero_register=rv32_zero_register,
        )
        if zero:
            solver.propagate()
        reads = compile_reference_reads(solver, ref, use_ranges=use_ranges)
        if reads.facts:
            read_certificates.append(reads)
        assumptions.update(reads.assumptions)
        fresh = [(e, tag) for e, tag in reads.facts if repr(e) not in installed]
        for expression, tag in fresh:
            solver.add_premise(expression, tag)
            installed.add(repr(expression))
        solver.propagate()
        aliases = close_affine_equalities(solver, fresh)
        definitions = check_source_definitions(
            solver, [(e, f"{ref.label}:c{i}") for i, e in enumerate(ref.constraints)]
        )
        factors = close_factor_equalities(solver)
        changed = bool(
            zero or fresh or reads.range_changes or aliases or definitions or factors
        )
        if hints and changed:
            _retry_rejected(solver, hints)
        if not changed:
            break
    return Reference(solver, context, assumptions, read_certificates)


def _evidence(verdict):
    if not isinstance(verdict, Implied):
        return verdict.note
    return ", ".join(
        (
            *verdict.premises,
            *(f"range {r}" for r in verdict.ranges),
            *(f"solved {tag}" for tag in verdict.solved),
        )
    )


def _goal(solver, defs, name, expression, detail):
    try:
        verdict = solver.implies(expression, defs)
    except LookupError as exc:
        return Obligation(
            name,
            "undecided",
            f"{detail}; {exc}",
            kind="stateful",
            reason="interface: mapping missing",
            query=expression,
        )
    return Obligation(
        name,
        "interface-field" if isinstance(verdict, Implied) else "undecided",
        f"{detail}; {_evidence(verdict)}",
        kind="stateful",
        reason="" if isinstance(verdict, Implied) else "interface: field equality",
        query=expression,
    )


def _pair_goals(solver, defs, name, reference, candidate):
    if len(reference["args"]) != len(candidate["args"]):
        return [
            Obligation(
                name,
                "undecided",
                "paired interaction arities differ",
                reason="interface: unsupported",
                kind="stateful",
            )
        ]
    out = [
        Obligation(
            f"{name}:mult", "interface-field", "identical multiplicity", kind="stateful"
        )
        if reference["mult"] == candidate["mult"]
        else _goal(
            solver,
            defs,
            f"{name}:mult",
            [reference["mult"], "-", candidate["mult"]],
            "paired multiplicities",
        )
    ]
    if isinstance(solver.implies(reference["mult"]), Implied):
        return out
    for slot, (left, right) in enumerate(
        zip(reference["args"], candidate["args"], strict=True)
    ):
        out.append(
            Obligation(
                f"{name}:a{slot}",
                "interface-field",
                "identical argument",
                kind="stateful",
            )
            if left == right
            else _goal(
                solver,
                defs,
                f"{name}:a{slot}",
                [reference["mult"], "*", [left, "-", right]],
                f"paired argument {slot}, gated by reference multiplicity",
            )
        )
    return out


def _read_witnesses(ref, cand, pairs, solver):
    """Only fresh free receive columns; recorded definitions take priority."""
    out = {}
    for left, right in pairs:
        if not isinstance(solver.implies_equal(left["mult"], solver.p - 1), Implied):
            continue
        # Memory reply = data and previous timestamp; requests stay goals.
        for source, target in zip(left["args"][2:], right["args"][2:], strict=True):
            if (
                isinstance(target, str)
                and target not in ref.columns
                and target not in cand.derived
                and variables(source) <= ref.columns
            ):
                out.setdefault(target, source)
    # Entry PC/time are environment replies too. Only the first receive is
    # an input; later receives and the final send remain computed goals.
    source_exec = [b for b in ref.bus_interactions if b["id"] == 0]
    target_exec = [b for b in cand.bus_interactions if b["id"] == 0]
    if (
        source_exec
        and target_exec
        and len(source_exec[0]["args"]) == len(target_exec[0]["args"]) == 2
        and isinstance(
            solver.implies_equal(source_exec[0]["mult"], solver.p - 1), Implied
        )
    ):
        for source, target in zip(
            source_exec[0]["args"], target_exec[0]["args"], strict=True
        ):
            if (
                isinstance(target, str)
                and target not in ref.columns
                and target not in cand.derived
                and variables(source) <= ref.columns
            ):
                out.setdefault(target, source)
    return out


def _execution_goals(ref, cand, solver, defs, mapping):
    left = [b for b in ref.bus_interactions if b["id"] == 0]
    right = [b for b in cand.bus_interactions if b["id"] == 0]
    if not left and not right:
        return []
    if (
        not left
        or not right
        or len(left) % 2
        or len(right) % 2
        or any(len(b["args"]) != 2 for b in (*left, *right))
    ):
        return [
            Obligation(
                f"{cand.label}:execution",
                "undecided",
                "unsupported execution endpoints",
                reason="interface: unsupported",
                kind="stateful",
            )
        ]
    out = []
    for access in range(len(right) // 2):
        recv, send = right[2 * access : 2 * access + 2]
        for kind, expression in (
            ("recv-role", [recv["mult"], "*", [recv["mult"], "+", 1]]),
            ("send-role", [send["mult"], "*", [send["mult"], "-", 1]]),
            ("access-activity", [recv["mult"], "+", send["mult"]]),
        ):
            out.append(
                _goal(
                    solver,
                    defs,
                    f"{cand.label}:exec-access{access}:{kind}",
                    expression,
                    "candidate execution role/activation",
                )
            )
    out += _pair_goals(solver, defs, f"{cand.label}:exec-entry", left[0], right[0])
    out += _pair_goals(solver, defs, f"{cand.label}:exec-exit", left[-1], right[-1])
    # Every target interior send must cancel its next receive under the same
    # witness. Never add the candidate's ordered contract as a premise.
    for edge in range(len(right) // 2 - 1):
        send, recv = right[2 * edge + 1], right[2 * edge + 2]
        out.append(
            _goal(
                solver,
                defs,
                f"{cand.label}:exec-link{edge}:mult",
                [send["mult"], "+", recv["mult"]],
                "candidate execution link multiplicities",
            )
        )
        for slot, (a, b) in enumerate(zip(send["args"], recv["args"], strict=True)):
            out.append(
                _goal(
                    solver,
                    defs,
                    f"{cand.label}:exec-link{edge}:a{slot}",
                    [send["mult"], "*", [a, "-", b]],
                    "candidate ordered execution contract",
                )
            )
    return out


def _other_stateful_goals(ref, cand, solver, defs):
    known = {0, 1, *STATELESS_BUSES, *ref.tuple_tables, *cand.tuple_tables}
    ids = sorted({b["id"] for c in (ref, cand) for b in c.bus_interactions} - known)
    out = []
    for bus in ids:
        left = [b for b in ref.bus_interactions if b["id"] == bus]
        right = [b for b in cand.bus_interactions if b["id"] == bus]
        if len(left) != len(right):
            out.append(
                Obligation(
                    f"{cand.label}:bus{bus}",
                    "undecided",
                    "an unknown stateful bus changes interaction count",
                    reason="interface: unsupported",
                    kind="stateful",
                )
            )
            continue
        for i, (a, b) in enumerate(zip(left, right, strict=True)):
            out += _pair_goals(solver, defs, f"{cand.label}:bus{bus}:{i}", a, b)
    return out


def check_with_interface(
    before,
    after,
    subs,
    directions,
    use_ranges=True,
    use_hints=True,
    use_constants=True,
    use_one_hot=True,
    use_case_split=True,
    use_active_selector=True,
    program_table=None,
    rv32_zero_register=False,
    reference_ranges=(),
    witness_fallback=True,
):
    from .check import step_hints

    table = VarTable()
    hints = step_hints(before, after, subs) if use_hints else []
    prepared_before = _reference(
        table,
        before,
        use_ranges,
        hints,
        use_constants,
        use_one_hot,
        use_case_split,
        reference_ranges=reference_ranges if "completeness" in directions else (),
        rv32_zero_register=rv32_zero_register,
    )
    plan = plan_memory(before, after, prepared_before.solver)
    if plan.supported:
        facts = plan.interior_equalities(before)
        for expression, tag in facts:
            prepared_before.solver.add_premise(expression, tag)
        prepared_before.solver.propagate()
        close_affine_equalities(prepared_before.solver, facts)
        if hints:
            _retry_rejected(prepared_before.solver, hints)
    validity = active_selector(before, after) if use_active_selector else None
    reports = []
    for direction in directions:
        if direction == "completeness":
            ref, cand, prepared = before, after, prepared_before
            pairs = [
                (memory_rows(before)[i], memory_rows(after)[j])
                for i, j in plan.kept_pairs
            ]
            reads = (
                _read_witnesses(ref, cand, pairs, prepared.solver)
                if plan.supported
                else {}
            )
            mapping = completeness_mapping(before, after, subs, read_witnesses=reads)
        else:
            ref, cand = after, before
            prepared = _reference(
                table,
                ref,
                use_ranges,
                (),
                use_constants,
                use_one_hot,
                use_case_split,
                validity.column if validity and validity.checked else None,
                reference_ranges=reference_ranges,
                rv32_zero_register=rv32_zero_register,
            )
            pairs = [
                (memory_rows(after)[j], memory_rows(before)[i])
                for i, j in plan.kept_pairs
            ]
            mapping = soundness_mapping(after, before, subs, prepared.solver)
            reads = (
                _read_witnesses(ref, cand, pairs, prepared.solver)
                if plan.supported
                else {}
            )
            for col, expression in reads.items():
                if col not in mapping.defs:
                    mapping.defs[col] = expression
                    mapping.source[col] = "interface read witness"
                    mapping.unmapped.discard(col)
                    mapping.unmapped_reason.pop(col, None)
        solver = prepared.solver
        complete_mapping(ref, cand, subs, mapping, solver)
        checked_execution_aliases(solver, cand)
        report = sweep(
            direction,
            ref,
            cand,
            mapping,
            solver,
            hints if direction == "completeness" else (),
            program_table,
        )
        report._reference_solver = solver
        report._reference_circuit = ref
        report._reference_read_certificates = prepared.read_certificates
        report.interface_model = "ordered-memory-interface-v1"
        report.model_assumptions = sorted(
            {prepared.execution.model or "", *plan.assumptions, *prepared.assumptions}
            - {""}
        )
        defs = solver.make_defs(mapping.defs)
        for check in prepared.execution.checks:
            report.obligations.append(
                Obligation(
                    f"{ref.label}:{check.name}",
                    "interface-model" if check.satisfied else "undecided",
                    check.detail + "; " + _evidence(check.verdict),
                    kind="stateful",
                    reason="" if check.satisfied else "interface: unsupported",
                )
            )
        if not plan.supported:
            for i, issue in enumerate(plan.issues):
                report.obligations.append(
                    Obligation(
                        f"{cand.label}:memory-plan{i}",
                        "undecided",
                        f"{issue.code}: {issue.message}; rows {issue.ordinals}",
                        kind="stateful",
                        reason="interface: unsupported",
                    )
                )
        else:
            report.obligations.append(
                Obligation(
                    f"{cand.label}:memory-plan",
                    "interface-model",
                    f"{plan.mode}: {len(plan.kept_pairs)} kept, {len(plan.interior_pairs)} certified interior pairs",
                    kind="stateful",
                )
            )
            for i, (left, right) in enumerate(pairs):
                report.obligations += _pair_goals(
                    solver, defs, f"{cand.label}:memory-pair{i}", left, right
                )
            # Removed rows are source facts only in completeness. Reconstruct
            # them as candidate goals in soundness, under the checked witness.
            if direction == "soundness":
                for index, pair in enumerate(plan.interior_pairs):
                    left, right = (
                        memory_rows(before)[pair.send],
                        memory_rows(before)[pair.recv],
                    )
                    report.obligations.append(
                        _goal(
                            solver,
                            defs,
                            f"{cand.label}:interior-mult{index}",
                            [left["mult"], "+", right["mult"]],
                            "removed candidate pair multiplicities cancel",
                        )
                    )
                for i, (expression, tag) in enumerate(plan.interior_equalities(before)):
                    report.obligations.append(
                        _goal(
                            solver,
                            defs,
                            f"{cand.label}:memory-interior{i}",
                            expression,
                            tag,
                        )
                    )
            inert = (
                plan.inert_after if direction == "completeness" else plan.inert_before
            )
            for ordinal in inert:
                report.obligations.append(
                    _goal(
                        solver,
                        defs,
                        f"{cand.label}:memory-inert{ordinal}",
                        memory_rows(cand)[ordinal]["mult"],
                        "inert memory row",
                    )
                )
        report.obligations += _execution_goals(ref, cand, solver, defs, mapping)
        report.obligations += _other_stateful_goals(ref, cand, solver, defs)
        if direction == "soundness" and validity:
            report.obligations += [
                Obligation(
                    f"{after.label}:selector:{name}",
                    "active-selector" if ok else "undecided",
                    f"{validity.column}: {name}",
                    reason="" if ok else "active selector side check",
                )
                for name, ok in validity.checks
            ]
        reports.append(report)
    if witness_fallback:
        from .interface_witness import finish_soundness_witness

        for report in reports:
            if report.direction == "soundness":
                finish_soundness_witness(
                    report,
                    before,
                    after,
                    subs,
                    {
                        "use_ranges": use_ranges,
                        "use_hints": use_hints,
                        "use_constants": use_constants,
                        "use_one_hot": use_one_hot,
                        "use_case_split": use_case_split,
                        "use_active_selector": use_active_selector,
                        "program_table": program_table,
                        "rv32_zero_register": rv32_zero_register,
                    },
                )
    return reports
