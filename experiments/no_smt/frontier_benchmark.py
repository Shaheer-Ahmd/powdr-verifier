"""Guarded M5 sweep with an exhaustive, replayable per-case residual inventory."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections import Counter, defaultdict
from dataclasses import asdict
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from experiments.no_smt.benchmark import NoSMT


def pass_results(steps):
    groups = defaultdict(list)
    for r in steps:
        groups[r["pass"], r["direction"]].append(r)
    return [
        {
            "pass": p,
            "direction": d,
            "steps": len(rs),
            "fully_discharged": sum(r["verified"] for r in rs),
            "errors": sum(r["error"] is not None for r in rs),
            "unmapped": sum(len(r["unmapped"]) for r in rs),
            "undecided": sum(
                v for r in rs for k, v in r["categories"].items() if "|undecided|" in k
            ),
            "reasons": dict(reason_counts(rs)),
        }
        for (p, d), rs in sorted(groups.items())
    ]


def reason_counts(rows):
    counts = Counter()
    for row in rows:
        for key, count in row["categories"].items():
            if "|undecided|" in key:
                counts[key.split("|", 2)[2]] += count
    return counts


def source_hash():
    h = hashlib.sha256()
    for path in sorted(Path("src").rglob("*.py")):
        h.update(str(path).encode())
        h.update(path.read_bytes())
    return h.hexdigest()


def run(args):
    start_hash = source_hash()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    journal_path = args.output.with_suffix(".steps.jsonl")
    journal_path.write_text("")
    with NoSMT() as guard:
        from src.lens.resolve import group_dir
        from src.paths import POWDR_DUMPS_DIR
        from src.polysolver import Opaque
        from src.polysolver.witness import _expr
        from src.redesign.corpus import run_sweep
        from src.redesign.program import ProgramTable

        program = (
            ProgramTable.from_elf(args.program_elf, args.program_sha256)
            if args.program_elf
            else None
        )
        residuals, contexts, witness_views = [], {}, {}

        def record(records, reports, before, after):
            with journal_path.open("a") as journal:
                for row in records:
                    journal.write(json.dumps(row) + "\n")
            for row, report in zip(records, reports, strict=True):
                if report is None:
                    continue
                context_id = ":".join((row["block"], row["pair"], report.direction))
                if report.witness_view:
                    witness_views[context_id] = report.witness_view
                unknowns = [o for o in report.obligations if o.rung == "undecided"]
                if not unknowns:
                    continue
                solver = getattr(report, "_reference_solver", None)
                defs = solver.make_defs(report.mapping.defs) if solver else None
                ref, cand = (
                    (before, after)
                    if report.direction == "completeness"
                    else (after, before)
                )
                if solver:
                    contexts[context_id] = {
                        "reference": ref.label,
                        "candidate": cand.label,
                        "assumptions": report.model_assumptions,
                        "premises": [[p.expr, p.tag] for p in solver._premises],
                        "domains": {
                            solver.table.name(v): [
                                d.lo,
                                d.hi,
                                sorted(d.values) if d.values is not None else None,
                                d.tags,
                            ]
                            for v, d in solver._domains.items()
                        },
                        "solved": {
                            solver.table.name(v): [
                                _expr(p, solver.table),
                                solver._solved_tag[v],
                            ]
                            for v, p in solver._solved.items()
                        },
                        "reference_buses": ref.bus_interactions,
                        "reference_read_certificates": [
                            asdict(c)
                            for c in getattr(report, "_reference_read_certificates", ())
                        ],
                    }
                for obligation in unknowns:
                    item = {
                        "id": f"{context_id}:{obligation.kind}:{obligation.name}",
                        "context": context_id,
                        "block": row["block"],
                        "pair": row["pair"],
                        "pass": row["pass"],
                        "direction": report.direction,
                        "kind": obligation.kind,
                        "name": obligation.name,
                        "reason": obligation.reason,
                        "detail": obligation.detail,
                        "query": obligation.query,
                        "decision": "unclassified",
                    }
                    suffix = obligation.name.rsplit(":", 1)[-1]
                    if (
                        obligation.kind == "bus"
                        and suffix.startswith("b")
                        and suffix[1:].isdigit()
                    ):
                        item["lookup"] = cand.stateless[int(suffix[1:])]
                    used = set()
                    from src.polysolver import variables

                    if obligation.query is not None:
                        used |= variables(obligation.query)
                    if "lookup" in item:
                        for e in [item["lookup"]["mult"], *item["lookup"]["args"]]:
                            used |= variables(e)
                    item["definitions"] = {
                        name: {"opaque": rhs.content, "kind": type(rhs).__name__}
                        if isinstance(rhs, Opaque)
                        else rhs
                        for name, rhs in report.mapping.defs.items()
                        if name in used
                    }
                    if solver and obligation.query is not None:
                        nf = solver.normal_form(obligation.query, defs)
                        item["reduced_query"] = (
                            None if nf is None else _expr(dict(nf), solver.table)
                        )
                    residuals.append(item)

        def progress(block, rows):
            print(
                block,
                {
                    d: sum(r["verified"] for r in rows if r["direction"] == d)
                    for d in ("completeness", "soundness")
                },
                flush=True,
            )

        data = run_sweep(
            "keccak",
            args.blocks,
            passes=args.passes,
            interface_model=True,
            include_stateful=True,
            program_table=program,
            rv32_zero_register=args.rv32_zero_register,
            on_pair=record,
            on_block=progress,
        )
        end_hash = source_hash()
        if guard.blocked:
            raise RuntimeError(f"forbidden solver attempts: {guard.blocked}")
        data["meta"].update(
            smt_calls=0,
            forbidden_attempts=0,
            source_sha256=start_hash,
            source_changed_during_run=start_hash != end_hash,
            non_git_subprocesses_blocked=True,
            python=sys.version.split()[0],
        )
        inputs = hashlib.sha256()
        for path in sorted(
            group_dir("keccak", POWDR_DUMPS_DIR).glob("apc_candidate_*.json")
        ):
            inputs.update(path.name.encode())
            inputs.update(path.read_bytes())
        data["meta"]["inputs_sha256"] = inputs.hexdigest()
        data["meta"]["runner_sha256"] = hashlib.sha256(
            Path(__file__).read_bytes()
        ).hexdigest()
        data["per_pass"] = pass_results(data["steps"])
        data["residuals"] = residuals
        args.output.parent.mkdir(parents=True, exist_ok=True)
        context_path = args.output.with_suffix(".contexts.json")
        data["context_file"] = str(context_path)
        witness_path = args.output.with_suffix(".witnesses.json")
        data["witness_file"] = str(witness_path)
        data["step_journal"] = str(journal_path)
        args.output.write_text(json.dumps(data, indent=2) + "\n")
        witness_path.write_text(json.dumps(witness_views))
        context_path.write_text(
            json.dumps(
                contexts,
                default=lambda x: (
                    sorted(x) if isinstance(x, (set, frozenset)) else str(x)
                ),
            )
        )
        print(json.dumps(data["per_pass"], indent=2), flush=True)
        print("residual cases", len(residuals), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--program-elf", type=Path)
    parser.add_argument("--program-sha256")
    parser.add_argument("--rv32-zero-register", action="store_true")
    parser.add_argument("--blocks", nargs="*", default=[])
    parser.add_argument("--passes", nargs="*", default=[])
    run(parser.parse_args())
