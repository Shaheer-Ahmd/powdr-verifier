"""Replay every goal under exhaustive candidate-only recipe witness views."""

from __future__ import annotations

import argparse
import itertools
import json
import sys
import time
from collections import Counter
from dataclasses import asdict
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from experiments.no_smt.benchmark import NoSMT


def identity_gadget_counterexamples(before, after, block, residuals):
    """Concrete models of the exact affected source gadget, not a full trace.

    These explain why identity is not justified by marker booleanity and its
    surviving lookup. Full candidate correctness is established separately
    by replaying every obligation under the new existential witness.
    """
    from src.polysolver import poly, variables
    from src.redesign.tables import is_row

    p = 2013265921
    out = []
    for residual in residuals:
        target = residual.query
        used = variables(target)
        marker = next(n for n in used if n.startswith("diff_marker__"))
        access = marker.split("@", 1)[0].rsplit("_", 1)[1]
        (cmp,) = [
            n for n in after.columns if n.startswith("cmp_result_" + access + "@")
        ]
        data = sorted(
            n
            for n in after.columns
            if n.startswith("b__") and n.split("@", 1)[0].endswith("_" + access)
        )
        markers = sorted(
            n
            for n in after.columns
            if n.startswith("diff_marker__")
            and n.split("@", 1)[0].endswith("_" + access)
        )
        (diff,) = [n for n in after.columns if n.startswith("diff_val_" + access + "@")]
        (inverse,) = [
            n
            for e in after.constraints
            if cmp in variables(e)
            for n in variables(e)
            if n.startswith("inv_of_sum_")
        ]
        allowed = {*data, *markers, cmp, diff, inverse}
        clauses = [
            (i, e)
            for i, e in enumerate(after.constraints)
            if variables(e) <= allowed and variables(e)
        ]
        lookups = [
            (i, bi)
            for i, bi in enumerate(after.stateless)
            if variables(bi["mult"]) & set(markers)
        ]

        def evaluate(e, env):
            return poly.expand(e, lambda column: poly.const(env[column], p), p).get(
                (), 0
            )

        found = None
        for limbs in itertools.product((0, 1, 2), repeat=len(data)):
            total = sum(limbs)
            common = {
                **dict(zip(data, limbs, strict=True)),
                cmp: int(total == 0),
                inverse: pow(total, -1, p) if total else 0,
            }
            for flags in itertools.product((0, 1), repeat=len(markers)):
                for difference in (1, 2, 256):
                    env = {
                        **common,
                        **dict(zip(markers, flags, strict=True)),
                        diff: difference,
                    }
                    if not all(evaluate(e, env) == 0 for _, e in clauses):
                        continue
                    if not all(
                        evaluate(bi["mult"], env) == 0
                        or is_row(bi["id"], [evaluate(e, env) for e in bi["args"]])
                        is True
                        for _, bi in lookups
                    ):
                        continue
                    result = evaluate(target, env)
                    if result:
                        found = {
                            "id": f"{block}:008->009:soundness:constraint:{residual.name}",
                            "scope": "exact affected source algebraic gadget, its surviving lookup and byte domains; unrelated trace assignment is not synthesized",
                            "assignment": env,
                            "target_value": result,
                            "source_constraint_indices": [i for i, _ in clauses],
                            "source_lookup_indices": [i for i, _ in lookups],
                        }
                        break
                if found:
                    break
            if found:
                break
        if found is None:
            raise AssertionError(f"no identity countermodel found for {residual.name}")
        out.append(found)
    return out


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
            record["identity_local_counterexamples"] = identity_gadget_counterexamples(
                before,
                after,
                block,
                [
                    o
                    for o in baseline.obligations
                    if o.rung == "undecided" and o.kind == "constraint"
                ],
            )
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
