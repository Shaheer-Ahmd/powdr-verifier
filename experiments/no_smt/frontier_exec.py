"""Exhaustively classify execution-chain and dropped-PC obligations, without SMT.

Execution chains use the explicit legacy ordered local-trace model. This is
an audit of that reference-side model and exact polynomial certificates, not
a claim that the unoptimized local AIR alone entails a consecutive window.
Dropped program lookups use only an independently supplied, fingerprinted ELF.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections import Counter
from itertools import pairwise
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from experiments.no_smt.benchmark import NoSMT
from src.lens.resolve import group_dir, index_block, list_blocks
from src.paths import POWDR_DUMPS_DIR
from src.polysolver import Implied, VarTable, poly
from src.redesign.adapter import reference_solver
from src.redesign.circuit import load_step, load_substitutions
from src.redesign.execution_interface import (
    ORDERED_MODEL,
    checked_execution_aliases,
    compile_execution_context,
)
from src.redesign.mapping import completeness_mapping, soundness_mapping
from src.redesign.program import ProgramTable
from src.redesign.stateful import check_traffic, complete_mapping
from src.redesign.sweep import sweep


def _key(solver, expression, defs=None):
    nf = (
        solver.normal_form(expression)
        if defs is None
        else solver.normal_form(expression, defs)
    )
    return None if nf is None else poly.zkey(dict(nf), solver.p)


def _proof(verdict):
    return {
        "rule": verdict.rule,
        "premises": verdict.premises,
        "ranges": verdict.ranges,
        "solved": verdict.solved,
    }


def audit_exec_block(block: str, root: Path | None = None) -> dict:
    before, after = (load_step("keccak", block, step, root) for step in ("000", "001"))
    subs = load_substitutions("keccak", block, root)
    solver = reference_solver(VarTable(), before, constants=True)
    mapping = completeness_mapping(before, after, subs)
    baseline = sweep("completeness", before, after, mapping, solver)
    context = compile_execution_context(solver, before, ordered_trace=True)
    if not context.supported:
        raise AssertionError((block, "execution model guard failed", context.checks))
    defs = solver.make_defs(mapping.defs)
    links = {}
    for expression, tag in context.equations:
        links.setdefault(_key(solver, expression), []).append(tag)
    cases = []
    for obligation in baseline.obligations:
        if obligation.rung != "undecided":
            continue
        if obligation.kind != "constraint" or ":c" not in obligation.name:
            raise AssertionError(
                (block, "unexpected nonalgebraic exec residual", obligation)
            )
        index = int(obligation.name.rsplit(":c", 1)[1])
        expression = after.constraints[index]
        matching = links.get(_key(solver, expression, defs), [])
        if not matching:
            raise AssertionError(
                (block, index, "not an exact contract link", expression)
            )
        family = (
            "timestamp-link"
            if any(t.endswith(":timestamp") for t in matching)
            else "pc-link"
        )
        cases.append(
            {
                "block": block,
                "pair": "000->001",
                "direction": "completeness",
                "obligation": obligation.name,
                "expression": expression,
                "family": family,
                "decision": "implement-in-redesign",
                "requires_reference_model": ORDERED_MODEL,
                "matching_contract_tags": matching,
                "reason": "exact field-normalized ordered execution link; no SMT search is needed",
            }
        )
    for expression, tag in context.equations:
        solver.add_premise(expression, tag)
    solver.propagate()
    for case in cases:
        verdict = solver.implies(case["expression"], defs)
        if not isinstance(verdict, Implied):
            raise TypeError((block, case["obligation"], verdict))
        case["certificate"] = _proof(verdict)
    aliases = checked_execution_aliases(solver, before)
    complete_mapping(before, after, subs, mapping, solver)
    completeness = sweep("completeness", before, after, mapping, solver)
    completeness.obligations += check_traffic(before, after, mapping, solver)

    reverse = reference_solver(VarTable(), after, constants=True)
    reverse_context = compile_execution_context(reverse, after, ordered_trace=True)
    if not reverse_context.supported:
        raise AssertionError((block, "reverse model guard failed"))
    for expression, tag in reverse_context.equations:
        reverse.add_premise(expression, tag)
    reverse.propagate()
    reverse_aliases = checked_execution_aliases(reverse, before)
    reverse_mapping = soundness_mapping(after, before, subs, reverse)
    complete_mapping(after, before, subs, reverse_mapping, reverse)
    soundness = sweep("soundness", after, before, reverse_mapping, reverse)
    soundness.obligations += check_traffic(after, before, reverse_mapping, reverse)
    return {
        "block": block,
        "pair": "000->001",
        "cases": cases,
        "model_checks": len(context.checks) + len(reverse_context.checks),
        "model_checks_passed": all(
            c.satisfied for c in (*context.checks, *reverse_context.checks)
        ),
        "reference_equations": len(context.equations),
        "checked_aliases": sum(
            isinstance(a.verdict, Implied) for a in (*aliases, *reverse_aliases)
        ),
        "completeness_discharged": completeness.verified,
        "soundness_discharged": soundness.verified,
        "remaining": [
            {"direction": report.direction, "name": o.name, "reason": o.reason}
            for report in (completeness, soundness)
            for o in report.obligations
            if o.rung == "undecided"
        ],
    }


def _constant(solver, expression, defs):
    nf = solver.normal_form(expression, defs)
    if nf == ():
        return 0
    if nf is not None and len(nf) == 1 and nf[0][0] == ():
        return nf[0][1]
    return None


def audit_dropped_pc(
    block: str, program: ProgramTable, root: Path | None = None
) -> list[dict]:
    directory = group_dir("keccak", root or POWDR_DUMPS_DIR)
    entries = index_block(directory, block)
    subs = load_substitutions("keccak", block, root)
    cases = []
    for left, right in pairwise(entries):
        if right.pass_name != "remove_disconnected":
            continue
        before, after = (
            load_step("keccak", block, f"{e.nnn:03d}", root) for e in (left, right)
        )
        solver = reference_solver(VarTable(), after, constants=True)
        mapping = soundness_mapping(after, before, subs, solver)
        report = sweep("soundness", after, before, mapping, solver)
        defs = solver.make_defs(mapping.defs)
        for obligation in report.obligations:
            if (
                obligation.rung != "undecided"
                or obligation.reason != "bus: pc_lookup not trusted"
            ):
                continue
            index = int(obligation.name.rsplit(":b", 1)[1])
            interaction = before.stateless[index]
            values = [_constant(solver, e, defs) for e in interaction["args"]]
            if any(value is None for value in values) or interaction["id"] != 2:
                raise AssertionError(
                    (block, obligation.name, "nonconstant PC residual")
                )
            if program.is_row(values) is not True:
                raise AssertionError(
                    (block, obligation.name, "ELF row mismatch", values)
                )
            cases.append(
                {
                    "block": block,
                    "pair": f"{left.nnn:03d}->{right.nnn:03d}",
                    "direction": "soundness",
                    "obligation": obligation.name,
                    "family": "dropped-program-row",
                    "decision": "implement-in-redesign",
                    "reason": "direct membership in the independently supplied program table; SMT cannot supply absent program contents",
                    "row": values,
                    "program_sha256": program.sha256,
                }
            )
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program-elf", type=Path, required=True)
    parser.add_argument("--program-sha256")
    parser.add_argument("--root", type=Path)
    parser.add_argument("--blocks", nargs="*", default=[])
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    with NoSMT() as guard:
        program = ProgramTable.from_elf(args.program_elf, args.program_sha256)
        directory = group_dir("keccak", args.root or POWDR_DUMPS_DIR)
        blocks = args.blocks or list_blocks(directory)
        execution, pc = [], []
        for block in blocks:
            execution.append(audit_exec_block(block, args.root))
            pc.extend(audit_dropped_pc(block, program, args.root))
            print(
                block,
                len(execution[-1]["cases"]),
                "exec cases,",
                len(pc),
                "PC cases",
                flush=True,
            )
        if guard.blocked:
            raise AssertionError("forbidden solver operation attempted")
        counts = Counter(
            case["family"] for block in execution for case in block["cases"]
        )
        counts.update(case["family"] for case in pc)
        result = {
            "metadata": {
                "source_model": ORDERED_MODEL,
                "program_elf": str(program.path),
                "program_sha256": program.sha256,
                "smt_calls": 0,
                "forbidden_attempts": guard.blocked,
                "legacy_model_sources": [
                    "src/bus_interactions/openvm_execution_bridge.py:21-31",
                    "src/bus_interactions/permutation_check.py:349-373",
                    "arie-btf/verifier-redesign/verifier-redesign.typ:1087-1267",
                    "arie-btf/durable/leanr-local-refinement-not-global-balance.md:81-87",
                ],
            },
            "summary": {
                "blocks": len(blocks),
                "cases": dict(counts),
                "exec_completeness_discharged": sum(
                    b["completeness_discharged"] for b in execution
                ),
                "exec_soundness_discharged": sum(
                    b["soundness_discharged"] for b in execution
                ),
                "model_checks": sum(b["model_checks"] for b in execution),
                "model_checks_passed": all(b["model_checks_passed"] for b in execution),
                "unclassified": 0,
                "route_to_smt": 0,
            },
            "execution": execution,
            "program_cases": pc,
        }
        inputs = hashlib.sha256()
        for path in sorted(directory.glob("apc_candidate_*.json")):
            inputs.update(path.name.encode())
            inputs.update(path.read_bytes())
        result["metadata"]["inputs_sha256"] = inputs.hexdigest()
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result["summary"], indent=2), flush=True)


if __name__ == "__main__":
    main()
