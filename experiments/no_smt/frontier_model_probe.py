"""Replay every residual step of a prior M5 inventory under the current source."""

from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from experiments.no_smt.benchmark import NoSMT
from experiments.no_smt.frontier_benchmark import source_hash
from src.polysolver.witness import _expr
from src.redesign.circuit import load_step, load_substitutions
from src.redesign.interface import check_with_interface
from src.redesign.program import ProgramTable


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    prior = json.loads(args.inventory.read_text())
    steps = sorted(
        {
            (r["block"], r["pair"], r["direction"])
            for r in prior["residuals"]
            if r["pass"] == "solver"
        }
    )
    metadata = prior["meta"]
    program = ProgramTable.from_elf(metadata["program_elf"], metadata["program_sha256"])
    start_hash, start = source_hash(), time.monotonic()
    rows, residuals, cases = [], [], []
    with NoSMT() as guard:
        for block, pair, direction in steps:
            n0, n1 = pair.split("->")
            report = check_with_interface(
                load_step("keccak", block, n0),
                load_step("keccak", block, n1),
                load_substitutions("keccak", block),
                (direction,),
                program_table=program,
                rv32_zero_register=True,
                witness_fallback=False,
            )[0]
            solver = report._reference_solver
            defs = solver.make_defs(report.mapping.defs)
            unknown = [o for o in report.obligations if o.rung == "undecided"]
            current = {(o.kind, o.name): o for o in report.obligations}
            for old in prior["residuals"]:
                if old["pass"] != "solver" or (
                    old["block"],
                    old["pair"],
                    old["direction"],
                ) != (block, pair, direction):
                    continue
                obligation = current.get((old["kind"], old["name"]))
                cases.append(
                    {
                        "id": old["id"],
                        "block": block,
                        "pair": pair,
                        "direction": direction,
                        "kind": old["kind"],
                        "name": old["name"],
                        "old_reason": old["reason"],
                        "latest_rung": obligation.rung
                        if obligation is not None
                        else "interface-inactive"
                        if report.verified
                        else "absent",
                        "latest_detail": obligation.detail
                        if obligation is not None
                        else "",
                        "decision": "implemented"
                        if obligation is not None
                        and obligation.rung != "undecided"
                        or obligation is None
                        and report.verified
                        else "investigate",
                    }
                )
            rows.append(
                {
                    "block": block,
                    "pair": pair,
                    "direction": direction,
                    "verified": report.verified,
                    "unmapped": sorted(report.mapping.unmapped),
                    "undecided": len(unknown),
                }
            )
            for obligation in unknown:
                key = (
                    solver.normal_form(obligation.query, defs)
                    if obligation.query is not None
                    else None
                )
                residuals.append(
                    {
                        "block": block,
                        "pair": pair,
                        "direction": direction,
                        "name": obligation.name,
                        "kind": obligation.kind,
                        "reason": obligation.reason,
                        "detail": obligation.detail,
                        "query": obligation.query,
                        "normal": _expr(dict(key), solver.table)
                        if key is not None
                        else None,
                    }
                )
            print(block, pair, report.verified, len(unknown), flush=True)
        if guard.blocked:
            raise RuntimeError(f"forbidden solver attempts: {guard.blocked}")
    result = {
        "meta": {
            "prior_inventory": str(args.inventory),
            "seconds": round(time.monotonic() - start, 3),
            "smt_calls": 0,
            "forbidden_attempts": 0,
            "source_sha256": start_hash,
            "source_changed_during_run": start_hash != source_hash(),
            "rv32_zero_register": True,
            "program_sha256": metadata["program_sha256"],
        },
        "steps": rows,
        "residuals": residuals,
        "cases": cases,
        "summary": {
            "steps": len(rows),
            "fully_discharged": sum(r["verified"] for r in rows),
            "remaining": len(residuals),
            "reasons": dict(Counter(r["reason"] for r in residuals)),
        },
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result["summary"], indent=2), flush=True)


if __name__ == "__main__":
    main()
