"""Replay every goal under exhaustive candidate-only recipe witness views."""

from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from dataclasses import asdict
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from experiments.no_smt.benchmark import NoSMT


def run(output):
    started = time.monotonic()
    with NoSMT() as guard:
        from src.redesign import interface
        from src.redesign.circuit import load_step, load_substitutions
        from src.redesign.program import ProgramTable
        from src.redesign.witness_view import plan_shared_recipe_witness

        frontier = json.loads(Path("reports/frontier-phase1.json").read_text())
        meta = frontier["meta"]
        program = ProgramTable.from_elf(
            Path(meta["program_elf"]), meta["program_sha256"]
        )
        results = []
        for block in ("2104736", "2106368"):
            before, after = (
                load_step("keccak", block, step) for step in ("008", "009")
            )
            subs = load_substitutions("keccak", block)
            (baseline,) = interface.check_with_interface(
                before, after, subs, ["soundness"], program_table=program
            )
            plan = plan_shared_recipe_witness(after, before, baseline._reference_solver)
            record = {
                "block": block,
                "pair": "008->009",
                "supported": plan.supported,
                "issues": plan.issues,
                "renames": plan.renames,
                "coverage_proofs": [asdict(p) for p in plan.coverage_proofs],
                "baseline_residuals": [
                    o.name for o in baseline.obligations if o.rung == "undecided"
                ],
                "leaves": [],
            }
            original_reference = interface._reference
            try:
                for leaf in plan.leaves:

                    def branch_reference(
                        *args,
                        original_reference=original_reference,
                        after=after,
                        leaf=leaf,
                        **kwargs,
                    ):
                        prepared = original_reference(*args, **kwargs)
                        if args[1] is after:
                            for name, lo, hi in leaf.reference_ranges:
                                prepared.solver.add_range(
                                    name,
                                    lo,
                                    hi,
                                    f"recipe-witness:branch{leaf.node}:{name}",
                                )
                            prepared.solver.propagate()
                        return prepared

                    interface._reference = branch_reference
                    (report,) = interface.check_with_interface(
                        plan.renamed_candidate,
                        after,
                        {**subs, **leaf.flat_defs},
                        ["soundness"],
                        program_table=program,
                    )
                    unresolved = [
                        o for o in report.obligations if o.rung == "undecided"
                    ]
                    record["leaves"].append(
                        {
                            **asdict(leaf),
                            "obligations": len(report.obligations),
                            "kinds": dict(Counter(o.kind for o in report.obligations)),
                            "unmapped": sorted(report.mapping.unmapped),
                            "undecided": [
                                {
                                    "name": o.name,
                                    "kind": o.kind,
                                    "reason": o.reason,
                                    "detail": o.detail,
                                    "query": o.query,
                                }
                                for o in unresolved
                            ],
                            "verified": report.verified,
                        }
                    )
                    print(
                        block,
                        "leaf",
                        leaf.node,
                        len(report.obligations),
                        "verified",
                        report.verified,
                        "undecided",
                        len(unresolved),
                        flush=True,
                    )
            finally:
                interface._reference = original_reference
            record["verified"] = plan.supported and all(
                r["verified"] for r in record["leaves"]
            )
            results.append(record)
        data = {
            "seconds": round(time.monotonic() - started, 3),
            "smt_calls": 0,
            "forbidden_attempts": guard.blocked,
            "records": results,
        }
        output.write_text(json.dumps(data, indent=2) + "\n")
        print(
            {
                "seconds": data["seconds"],
                "verified": [r["verified"] for r in results],
                "forbidden_attempts": guard.blocked,
            },
            flush=True,
        )
        return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path, default=Path("reports/frontier-witness.json")
    )
    args = parser.parse_args()
    run(args.output)
