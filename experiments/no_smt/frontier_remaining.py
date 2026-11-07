"""Exhaustive solver/rule_based case inventory and finite-query ablation.

Read-only sweep-DB cases select the exact baseline obligations. Both runs
rebuild their reference solvers from source dumps; no cached verdict is
trusted. The finite-query constructor policy is fixed for each run,
including local quotient forks and initial checked-hint processing.
"""

from __future__ import annotations

import argparse
import json
import sqlite3
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from experiments.no_smt.benchmark import NoSMT
from src.polysolver import PolySolver, VarTable, variables
from src.polysolver.witness import _expr
from src.redesign import sweep as sweep_module
from src.redesign.adapter import reference_solver
from src.redesign.check import step_hints
from src.redesign.circuit import load_step, load_substitutions
from src.redesign.mapping import completeness_mapping, soundness_mapping


def baseline_cases(path: Path, run: int):
    connection = sqlite3.connect(f"file:{path.resolve()}?mode=ro", uri=True)
    connection.row_factory = sqlite3.Row
    return [
        dict(row)
        for row in connection.execute(
            "SELECT s.block,s.pair,s.pass,s.direction,u.* FROM steps s "
            "JOIN undecided u ON u.step_id=s.id WHERE s.run_id=? "
            "AND s.pass IN ('solver','rule_based') "
            "ORDER BY s.pass,s.block,s.pair,s.direction,u.ob",
            (run,),
        )
    ]


def make_reference(before, after, subs, direction, enabled):
    original = PolySolver.__init__

    def policy(self, *args, **kwargs):
        kwargs["finite_queries"] = enabled
        original(self, *args, **kwargs)

    PolySolver.__init__ = policy
    try:
        ref, cand = (before, after) if direction == "completeness" else (after, before)
        hints = step_hints(before, after, subs) if direction == "completeness" else []
        solver = reference_solver(VarTable(), ref, hints=hints, constants=True)
        mapping = (
            completeness_mapping(before, after, subs)
            if direction == "completeness"
            else soundness_mapping(after, before, subs, solver)
        )
        report = sweep_module.sweep(direction, ref, cand, mapping, solver, hints)
        return solver, mapping, report, cand
    finally:
        PolySolver.__init__ = original


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=Path("reports/sweeps.db"))
    parser.add_argument("--run", type=int, default=3)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    start = time.monotonic()
    cases = baseline_cases(args.db, args.run)
    grouped = defaultdict(list)
    for row in cases:
        grouped[row["block"], row["pair"], row["direction"]].append(row)
    inventory, summaries = [], Counter()
    sweep_module.DISCHARGED += ("finite-identity",)
    with NoSMT() as guard:
        for (block, pair, direction), rows in grouped.items():
            n0, n1 = pair.split("->")
            before, after = (
                load_step("keccak", block, n0),
                load_step("keccak", block, n1),
            )
            subs = load_substitutions("keccak", block)
            old_solver, old_map, old_report, candidate = make_reference(
                before, after, subs, direction, False
            )
            old = {o.name.rsplit(":", 1)[-1]: o for o in old_report.obligations}
            _, _, new_report, _ = make_reference(
                before, after, subs, direction, True
            )
            new = {o.name.rsplit(":", 1)[-1]: o for o in new_report.obligations}
            defs = old_solver.make_defs(old_map.defs)
            for row in rows:
                ob = row["ob"]
                target = (
                    candidate.constraints[int(ob[1:])]
                    if row["kind"] == "constraint"
                    else candidate.stateless[int(ob[1:])]
                )
                expressions = (
                    [target]
                    if row["kind"] == "constraint"
                    else [target["mult"], *target["args"]]
                )
                normal = []
                for expression in expressions:
                    nf = old_solver.normal_form(expression, defs)
                    normal.append(
                        _expr(dict(nf), old_solver.table) if nf is not None else None
                    )
                names = set().union(*(variables(e) for e in expressions))
                domains = {}
                for name in sorted(names):
                    v = old_solver.table.var(name)
                    d = old_solver._domains.get(v)
                    if d:
                        domains[name] = {
                            "lo": d.lo,
                            "hi": d.hi,
                            "values": sorted(d.values) if d.values else None,
                        }
                summaries[row["pass"], direction, "baseline_undecided"] += (
                    old[ob].rung == "undecided"
                )
                summaries[row["pass"], direction, "finite_closed"] += (
                    old[ob].rung == "undecided" and new[ob].rung != "undecided"
                )
                inventory.append(
                    {
                        "block": block,
                        "pair": pair,
                        "pass": row["pass"],
                        "direction": direction,
                        "obligation": ob,
                        "kind": row["kind"],
                        "reason": row["reason"],
                        "shape": row["shape"],
                        "baseline_rung": old[ob].rung,
                        "finite_rung": new[ob].rung,
                        "target": target,
                        "normal": normal,
                        "domains": domains,
                        "disposition": "implemented: finite-identity"
                        if new[ob].rung != "undecided"
                        else "investigate",
                    }
                )
            print(
                block,
                pair,
                direction,
                dict(Counter(o.rung for o in new_report.obligations)),
                flush=True,
            )
        if guard.blocked:
            raise RuntimeError("a forbidden solver operation was attempted")
    result = {
        "meta": {
            "baseline_run": args.run,
            "cases": len(cases),
            "seconds": round(time.monotonic() - start, 2),
            "smt_calls": 0,
            "forbidden_attempts": guard.blocked,
        },
        "summary": {"|".join(k): v for k, v in summaries.items()},
        "cases": inventory,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result["summary"], indent=2), flush=True)


if __name__ == "__main__":
    main()
