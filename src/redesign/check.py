"""Run the mapping and the sweep for one Before/After step, in either direction."""

from __future__ import annotations

from pathlib import Path

from src.polysolver import Expr, VarTable, variables

from .adapter import reference_solver
from .circuit import Circuit, load_step, load_substitutions
from .mapping import completeness_mapping, soundness_mapping
from .sweep import Obligation, Report, sweep
from .validity import active_selector

DIRECTIONS = ("completeness", "soundness")


def step_hints(before: Circuit, after: Circuit, subs: dict) -> list[tuple[str, Expr]]:
    """powdr's substitutions for the columns this step removed, in file order.

    Each is a candidate solved equation x = t over Before's columns. They are
    hints only: PolySolver checks every one before using it. An entry whose t
    mentions a column Before does not have cannot be checked and is skipped.
    """
    gone = before.columns - after.columns
    return [
        (x, t) for x, t in subs.items() if x in gone and variables(t) <= before.columns
    ]


def check_step(
    before: Circuit,
    after: Circuit,
    subs: dict,
    directions=DIRECTIONS,
    use_ranges: bool = True,
    use_hints: bool = True,
    use_constants: bool = True,
    use_one_hot: bool = True,
    use_case_split: bool = True,
    include_stateful: bool = False,
    use_active_selector: bool = True,
    program_table=None,
    interface_model: bool = False,
    rv32_zero_register: bool = False,
) -> list[Report]:
    """Completeness: Before is the reference. Soundness: After is."""
    if interface_model or rv32_zero_register:
        from .interface import check_with_interface

        return check_with_interface(
            before,
            after,
            subs,
            directions,
            use_ranges,
            use_hints,
            use_constants,
            use_one_hot,
            use_case_split,
            use_active_selector,
            program_table,
            rv32_zero_register=rv32_zero_register,
        )
    table = VarTable()  # one per step, shared by both directions
    reports = []
    if "completeness" in directions:
        # Completeness only: the hints are about Before's columns. In the
        # soundness direction the same substitutions already define w.
        hints = step_hints(before, after, subs) if use_hints else []
        solver = reference_solver(
            table, before, use_ranges, hints, use_constants, use_one_hot, use_case_split
        )
        m = completeness_mapping(before, after, subs)
        if include_stateful:
            from .stateful import complete_mapping

            complete_mapping(before, after, subs, m, solver)
        report = sweep("completeness", before, after, m, solver, hints, program_table)
        if include_stateful:
            from .stateful import check_traffic

            report.obligations += check_traffic(before, after, m, solver)
        reports.append(report)
    if "soundness" in directions:
        validity = active_selector(before, after) if use_active_selector else None
        solver = reference_solver(
            table,
            after,
            use_ranges,
            constants=use_constants,
            one_hot=use_one_hot,
            case_split=use_case_split,
            active_selector=validity.column if validity and validity.checked else None,
        )
        m = soundness_mapping(
            after, before, subs, solver
        )  # <- Polysolver used to find missing witnesses
        if include_stateful:
            from .stateful import complete_mapping

            complete_mapping(after, before, subs, m, solver)
        report = sweep(
            "soundness", after, before, m, solver, program_table=program_table
        )
        if validity:
            report.obligations += [
                Obligation(
                    f"{after.label}:selector:{name}",
                    "active-selector" if ok else "undecided",
                    f"{validity.column}: {name}",
                    reason="" if ok else "active selector side check",
                )
                for name, ok in validity.checks
            ]
        if include_stateful:
            from .stateful import check_traffic

            report.obligations += check_traffic(after, before, m, solver)
        reports.append(report)
    return reports


def check(
    group: str,
    block: str,
    step_from: str,
    step_to: str,
    directions=DIRECTIONS,
    use_ranges: bool = True,
    root: Path | None = None,
    use_hints: bool = True,
    use_constants: bool = True,
    use_one_hot: bool = True,
    use_case_split: bool = True,
    include_stateful: bool = False,
    use_active_selector: bool = True,
    program_table=None,
    interface_model: bool = False,
    rv32_zero_register: bool = False,
) -> list[Report]:
    before = load_step(group, block, step_from, root)
    after = load_step(group, block, step_to, root)
    subs = load_substitutions(group, block, root)
    return check_step(
        before,
        after,
        subs,
        directions,
        use_ranges,
        use_hints,
        use_constants,
        use_one_hot,
        use_case_split,
        include_stateful,
        use_active_selector,
        program_table,
        interface_model,
        rv32_zero_register,
    )
