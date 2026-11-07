"""Reproducible, guarded no-SMT full-pass measurement.

Run with the repository virtualenv's Python, from the checkout to measure:
    python /path/to/experiment/experiments/no_smt/benchmark.py --output results.json

For the untouched 8333e6c baseline use --baseline. Only the new conservative
traffic audit is loaded from the experimental checkout in that mode; every
mapping and algebraic/lookup verdict comes from the baseline source tree.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.abc
import json
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path


class NoSMT(importlib.abc.MetaPathFinder):
    """Fail closed on solver imports and every subprocess except Git metadata."""

    def __init__(self):
        self.blocked = 0
        self.original_popen = subprocess.Popen

    def find_spec(self, fullname, path=None, target=None):
        if fullname.split(".")[0] in {"z3", "pysmt", "cvc5", "yices", "pyboolector"}:
            self.blocked += 1
            raise RuntimeError(f"SMT import forbidden in this benchmark: {fullname}")

    def popen(self, args, *a, **kw):
        if isinstance(args, (str, bytes)) or Path(str(args[0])).name != "git":
            self.blocked += 1
            raise RuntimeError(f"subprocess forbidden in this benchmark: {args!r}")
        return self.original_popen(args, *a, **kw)

    def __enter__(self):
        for name in tuple(sys.modules):
            self.find_spec(name)
        sys.meta_path.insert(0, self)
        subprocess.Popen = self.popen
        return self

    def __exit__(self, *_):
        sys.meta_path.remove(self)
        subprocess.Popen = self.original_popen


def summarize(data):
    pairs = defaultdict(list)
    for step in data["steps"]:
        pairs[step["block"], step["pair"]].append(step)
    by_pass = defaultdict(lambda: Counter(total=0, discharged=0))
    for reports in pairs.values():
        row = by_pass[reports[0]["pass"]]
        row["total"] += 1
        row["discharged"] += len(reports) == 2 and all(r["verified"] for r in reports)
    return {
        "pairs": len(pairs),
        "fully_discharged": sum(r["discharged"] for r in by_pass.values()),
        "directions_discharged": dict(
            Counter(r["direction"] for r in data["steps"] if r["verified"])
        ),
        "by_pass": dict(sorted(by_pass.items())),
        "undecided": dict(
            Counter(
                {
                    d: sum(
                        v
                        for r in data["steps"]
                        if r["direction"] == d
                        for k, v in r["categories"].items()
                        if "|undecided|" in k
                    )
                    for d in ("completeness", "soundness")
                }
            )
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--group", default="keccak")
    parser.add_argument("--blocks", nargs="*", default=[])
    parser.add_argument("--passes", nargs="*", default=[])
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--program-elf", type=Path)
    parser.add_argument("--program-sha256")
    args = parser.parse_args()
    sys.path.insert(0, str(Path.cwd()))
    with NoSMT() as guard:
        import src.redesign
        from src.redesign import corpus

        if args.baseline:
            src.redesign.__path__.append(
                str(Path(__file__).resolve().parents[2] / "src" / "redesign")
            )
        program = None
        if args.program_elf:
            from src.redesign.program import ProgramTable

            program = ProgramTable.from_elf(args.program_elf, args.program_sha256)

        if args.baseline:
            from src.polysolver import VarTable
            from src.redesign import sweep
            from src.redesign.adapter import reference_solver
            from src.redesign.check import step_hints

            # Use only the new audit, not the experimental solver or mapping.
            from src.redesign.stateful import check_traffic, complete_mapping

            sweep.DISCHARGED += ("traffic-equality", "program-row")
            if program:
                old_lookup = sweep._by_tables_or_congruence

                def with_program(name, bi, defs, solver, ref, ref_index, mapped):
                    ob = old_lookup(name, bi, defs, solver, ref, ref_index, mapped)
                    if ob is None or ob.reason != "bus: pc_lookup not trusted":
                        return ob
                    key = sweep._normal_key(solver, bi, defs)
                    values = [sweep._constant(a) for a in key[2]]
                    if program.is_row(values) is True:
                        return sweep.Obligation(
                            name,
                            "program-row",
                            f"ELF sha256 {program.sha256}",
                            via_mapping=mapped,
                            kind="bus",
                        )
                    return ob

                sweep._by_tables_or_congruence = with_program
            original_check = corpus.check_step

            def audited(before, after, subs, *pos, **kw):
                reports = original_check(before, after, subs, *pos, **kw)
                for report in reports:
                    ref, cand = (
                        (before, after)
                        if report.direction == "completeness"
                        else (after, before)
                    )
                    hints = (
                        step_hints(before, after, subs)
                        if report.direction == "completeness"
                        else []
                    )
                    solver = reference_solver(
                        VarTable(), ref, hints=hints, constants=True
                    )
                    complete_mapping(ref, cand, subs, report.mapping, solver)
                    report.obligations += check_traffic(
                        ref, cand, report.mapping, solver
                    )
                return reports

            corpus.check_step = audited
            extra = {}
        else:
            extra = {"include_stateful": True, "program_table": program}

        def progress(block, records):
            print(
                f"{block}: {sum(r['verified'] for r in records)}/{len(records)} directions",
                flush=True,
            )

        data = corpus.run_sweep(
            args.group, args.blocks, passes=args.passes, on_block=progress, **extra
        )
        for record in data["steps"]:
            record["verified_without_program"] = record["verified"] and not any(
                "|program-row|" in k for k in record["categories"]
            )
        if guard.blocked:
            raise RuntimeError(
                f"benchmark attempted {guard.blocked} forbidden solver operations"
            )
        data["meta"].update(
            stateful_traffic=True,
            smt_calls=0,
            forbidden_attempts=guard.blocked,
            solver_imports_blocked=True,
            non_git_subprocesses_blocked=True,
            baseline=args.baseline,
            program_elf=str(program.path) if program else None,
            program_sha256=program.sha256 if program else None,
            python=sys.version.split()[0],
        )
        source_root = Path(__file__).resolve().parents[2]
        digest = hashlib.sha256()
        for name in (
            "experiments/no_smt/benchmark.py",
            "src/redesign/stateful.py",
            "src/redesign/program.py",
        ):
            digest.update(name.encode())
            digest.update((source_root / name).read_bytes())
        data["meta"]["audit_sha256"] = digest.hexdigest()
        source = hashlib.sha256()
        for path in sorted((Path.cwd() / "src").rglob("*.py")):
            source.update(str(path.relative_to(Path.cwd())).encode())
            source.update(path.read_bytes())
        data["meta"]["source_sha256"] = source.hexdigest()
        from src.lens.resolve import group_dir
        from src.paths import POWDR_DUMPS_DIR

        inputs = hashlib.sha256()
        for path in sorted(
            group_dir(args.group, POWDR_DUMPS_DIR).glob("apc_candidate_*.json")
        ):
            inputs.update(path.name.encode())
            inputs.update(path.read_bytes())
        data["meta"]["inputs_sha256"] = inputs.hexdigest()
        data["summary"] = summarize(data)
        without_program = []
        for record in data["steps"]:
            categories = Counter()
            for key, count in record["categories"].items():
                if "|program-row|" in key:
                    key = "bus|undecided|bus: pc_lookup not trusted"
                categories[key] += count
            without_program.append(
                {
                    **record,
                    "verified": record["verified_without_program"],
                    "categories": dict(categories),
                }
            )
        data["summary_without_program"] = summarize({"steps": without_program})
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(data, indent=2) + "\n")
        print(json.dumps(data["summary"], indent=2), flush=True)


if __name__ == "__main__":
    main()
