"""``redesign check keccak 2106332 008 009`` - per-constraint check of one step.

``redesign sweep keccak`` runs every adjacent step of every block (or the given
blocks) and prints a report; ``redesign report FILE`` re-displays a saved sweep.
Every sweep is recorded in reports/sweeps.db; ``redesign db`` lists, shows and
compares the recorded runs."""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

from rich.console import Console

from src.lens.resolve import ResolveError

from .check import DIRECTIONS, check
from .corpus import run_sweep
from .db import DEFAULT_PATH, Filters, SweepDB
from .display import render
from .mapping import MissingDefinition
from .sweep import Report


def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="redesign", description=__doc__)
    sub = p.add_subparsers(dest="command", required=True)
    c = sub.add_parser("check", help="map and sweep one Before -> After step")
    c.add_argument("group", help="dump group, e.g. keccak")
    c.add_argument("block", help="candidate id, e.g. 2106332")
    c.add_argument("step_from", help="Before step (NNN or pass name)")
    c.add_argument("step_to", help="After step (NNN or pass name)")
    c.add_argument("--direction", choices=("both",) + DIRECTIONS, default="both")
    c.add_argument(
        "--no-ranges", action="store_true", help="drop the byte-range premises"
    )
    c.add_argument(
        "--no-hints", action="store_true", help="ignore powdr's substitutions as hints"
    )
    c.add_argument(
        "--no-constants",
        action="store_true",
        help="do not pin a variable from a premise x - c",
    )
    c.add_argument(
        "--no-one-hot",
        action="store_true",
        help="derive no booleanity or other multi-value domains, no flag pins",
    )
    c.add_argument(
        "--no-case-split",
        action="store_true",
        help="skip rule C (a case split over finite sets when a hint about a three-valued variable fails its check)",
    )
    c.add_argument(
        "--no-trust-program",
        action="store_true",
        help="do not evaluate PcLookups against the block's own instructions",
    )
    c.add_argument(
        "--no-nowrap-pins",
        action="store_true",
        help="skip rule S' (pin the summands of a ranged sum that cannot wrap to 0)",
    )
    c.add_argument(
        "--no-integer-bounds",
        action="store_true",
        help="skip rule IB (a linear premise over ranged variables that cannot wrap"
        " narrows their ranges)",
    )
    c.add_argument(
        "--no-nonzero-factors",
        action="store_true",
        help="skip rule NZ (a factor whose interval holds no multiple of p is nonzero,"
        " so the product of the other factors is 0)",
    )
    c.add_argument(
        "--no-range-transfer",
        action="store_true",
        help="skip rule RT (an accepted hint x = t carries x's range over to t)",
    )
    c.add_argument(
        "--no-query-split",
        action="store_true",
        help="skip rule QC (a query that holds in every case of its finite-set"
        " variables holds)",
    )
    c.add_argument(
        "--no-gated-ranges",
        action="store_true",
        help="skip rule GR (a lookup's bound, gated by a multiplicity that is not"
        " a known constant, holds once the multiplicity is shown nonzero)",
    )
    c.add_argument(
        "--no-query-split-forks",
        action="store_true",
        help="skip rule QC's fork tier (a case the cheap check misses is checked"
        " in a fork with the query's finite-set variables fixed)",
    )
    c.add_argument(
        "--no-case-hull",
        action="store_true",
        help="skip rule H (a rejected hint's variable with no range gets the hull"
        " of its ranges over the cases of a finite-set group)",
    )
    c.add_argument(
        "--no-lookup-ranges",
        action="store_true",
        help="take no ranges from the reference's own range and bitwise lookups"
        " (constant nonzero multiplicity, bare columns)",
    )
    c.add_argument(
        "--no-lookup-facts",
        action="store_true",
        help="add no polynomial facts from the reference's bitwise and range lookups (M4i)",
    )
    c.add_argument(
        "--no-table-rung",
        action="store_true",
        help="do not discharge lookups by table semantics (ranges, xor identities; M4i)",
    )
    c.add_argument(
        "--no-trust-x0",
        action="store_true",
        help="do not trust that register x0 reads 0 (powdr's optimizer assumes it)",
    )
    c.add_argument(
        "--no-trust-execution",
        action="store_true",
        help="drop the APC execution assumption (entry pc, every instruction runs,"
        " execution-bus send = next receive)",
    )
    c.add_argument(
        "--no-program-facts",
        action="store_true",
        help="add no premises from the program row at a PcLookup's constant pc",
    )
    c.add_argument(
        "--no-recipe-witness",
        action="store_true",
        help="soundness: use none of powdr's recipes (IfEqZero read by rule I), neither"
        " for columns the witness search and 0 could not map nor for shared columns"
        " that get their first is_new = false recipe at this step",
    )
    c.add_argument("--root", type=Path, help="dump root (default: powdr-dumps)")
    c.add_argument("--json", action="store_true", help="machine-readable output")
    c.add_argument("-v", "--verbose", action="store_true", help="list every obligation")

    s = sub.add_parser("sweep", help="check every adjacent step across blocks")
    s.add_argument("group", help="dump group, e.g. keccak")
    s.add_argument("blocks", nargs="*", help="candidate ids (default: all)")
    s.add_argument("--direction", choices=("both",) + DIRECTIONS, default="both")
    s.add_argument(
        "--no-ranges", action="store_true", help="drop the byte-range premises"
    )
    s.add_argument(
        "--no-hints", action="store_true", help="ignore powdr's substitutions as hints"
    )
    s.add_argument(
        "--no-constants",
        action="store_true",
        help="do not pin a variable from a premise x - c",
    )
    s.add_argument(
        "--no-one-hot",
        action="store_true",
        help="derive no booleanity or other multi-value domains, no flag pins",
    )
    s.add_argument(
        "--no-case-split",
        action="store_true",
        help="skip rule C (a case split over finite sets when a hint about a three-valued variable fails its check)",
    )
    s.add_argument(
        "--no-trust-program",
        action="store_true",
        help="do not evaluate PcLookups against the block's own instructions",
    )
    s.add_argument(
        "--no-nowrap-pins",
        action="store_true",
        help="skip rule S' (pin the summands of a ranged sum that cannot wrap to 0)",
    )
    s.add_argument(
        "--no-integer-bounds",
        action="store_true",
        help="skip rule IB (a linear premise over ranged variables that cannot wrap"
        " narrows their ranges)",
    )
    s.add_argument(
        "--no-nonzero-factors",
        action="store_true",
        help="skip rule NZ (a factor whose interval holds no multiple of p is nonzero,"
        " so the product of the other factors is 0)",
    )
    s.add_argument(
        "--no-range-transfer",
        action="store_true",
        help="skip rule RT (an accepted hint x = t carries x's range over to t)",
    )
    s.add_argument(
        "--no-query-split",
        action="store_true",
        help="skip rule QC (a query that holds in every case of its finite-set"
        " variables holds)",
    )
    s.add_argument(
        "--no-gated-ranges",
        action="store_true",
        help="skip rule GR (a lookup's bound, gated by a multiplicity that is not"
        " a known constant, holds once the multiplicity is shown nonzero)",
    )
    s.add_argument(
        "--no-query-split-forks",
        action="store_true",
        help="skip rule QC's fork tier (a case the cheap check misses is checked"
        " in a fork with the query's finite-set variables fixed)",
    )
    s.add_argument(
        "--no-case-hull",
        action="store_true",
        help="skip rule H (a rejected hint's variable with no range gets the hull"
        " of its ranges over the cases of a finite-set group)",
    )
    s.add_argument(
        "--no-lookup-ranges",
        action="store_true",
        help="take no ranges from the reference's own range and bitwise lookups"
        " (constant nonzero multiplicity, bare columns)",
    )
    s.add_argument(
        "--no-lookup-facts",
        action="store_true",
        help="add no polynomial facts from the reference's bitwise and range lookups (M4i)",
    )
    s.add_argument(
        "--no-table-rung",
        action="store_true",
        help="do not discharge lookups by table semantics (ranges, xor identities; M4i)",
    )
    s.add_argument(
        "--no-trust-x0",
        action="store_true",
        help="do not trust that register x0 reads 0 (powdr's optimizer assumes it)",
    )
    s.add_argument(
        "--no-trust-execution",
        action="store_true",
        help="drop the APC execution assumption (entry pc, every instruction runs,"
        " execution-bus send = next receive)",
    )
    s.add_argument(
        "--no-program-facts",
        action="store_true",
        help="add no premises from the program row at a PcLookup's constant pc",
    )
    s.add_argument(
        "--no-recipe-witness",
        action="store_true",
        help="soundness: use none of powdr's recipes (IfEqZero read by rule I), neither"
        " for columns the witness search and 0 could not map nor for shared columns"
        " that get their first is_new = false recipe at this step",
    )
    s.add_argument(
        "--pass",
        dest="passes",
        action="append",
        default=[],
        metavar="NAME",
        help="only the steps of this pass (repeatable; 'final' for the last step)",
    )
    s.add_argument("--root", type=Path, help="dump root (default: powdr-dumps)")
    s.add_argument("--save", type=Path, help="also write the results as JSON")
    s.add_argument("--json", action="store_true", help="one JSON line per step")
    s.add_argument("--label", help="a note for this run in the database")
    s.add_argument("--db", type=Path, help="record into this database instead")
    s.add_argument("--no-db", action="store_true", help="do not record this run")
    _add_display_args(s)

    r = sub.add_parser("report", help="display a sweep saved with --save")
    r.add_argument("file", type=Path)
    _add_display_args(r)

    d = sub.add_parser("db", help="recorded sweeps: list, show, compare, drop")
    d.add_argument("--db", type=Path, help="database (default: reports/sweeps.db)")
    dsub = d.add_subparsers(dest="db_command", required=True)
    runs = dsub.add_parser("runs", help="list the recorded runs, newest first")
    runs.add_argument("--limit", type=int, default=20)
    show = dsub.add_parser(
        "show",
        help="one run: by pass and step; narrow with the filters",
        description="Without filters: every pass, then the steps with most undecided"
        " obligations. --pass/--block: reasons, shapes, hints and steps there"
        " (--block, --pair: every pass too)."
        " --pair: the same for one step of every block (with --block: one step)."
        " --reason/--shape: the obligations themselves. --hints: hint verdicts."
        " --vs BASE: what changed since BASE.",
    )
    show.add_argument("run", nargs="?", type=int, help="run id (default: latest finished)")
    show.add_argument("--pass", dest="pass_", metavar="NAME")
    show.add_argument("--direction", choices=DIRECTIONS)
    show.add_argument("--kind", choices=("constraint", "bus"))
    show.add_argument("--block")
    show.add_argument(
        "--pair", type=_pair, metavar="FROM->TO", help="one step, e.g. 002->003 (or 2->3)"
    )
    show.add_argument("--reason", help="undecided reason, or a prefix of one")
    show.add_argument("--shape", help="shape id (from the shapes table), or a prefix")
    show.add_argument("--hints", action="store_true", help="rejected hints, by kind and family")
    show.add_argument("--accepted", action="store_true", help="with --hints: accepted ones")
    show.add_argument("--vs", type=int, metavar="BASE", help="compare with run BASE")
    show.add_argument("--limit", type=int, default=20, help="rows in lists")
    show.add_argument("--top", type=int, default=15, help="rows in grouped tables")
    drop = dsub.add_parser("drop", help="delete a run and all its rows")
    drop.add_argument("run", type=int)
    return p


def _add_display_args(p: argparse.ArgumentParser) -> None:
    p.add_argument("--no-legend", action="store_true", help="hide 'How to read this'")
    p.add_argument("--top", type=int, default=15, help="recurring problem rows shown")
    p.add_argument("--by-block", action="store_true", help="add a per-block table")
    p.add_argument(
        "--examples",
        type=int,
        default=0,
        metavar="N",
        help="show N example undecided obligations per reason",
    )


def _pair(text: str) -> str:
    """'2->3', '002->003' or '2 3' as the sweep writes it: '002->003'."""
    nums = re.findall(r"\d+", text)
    if len(nums) != 2:
        raise argparse.ArgumentTypeError(f"expected two step numbers, like 002->003: {text!r}")
    return "->".join(f"{int(n):03d}" for n in nums)


def _display(args, data: dict) -> None:
    render(
        data,
        legend=not args.no_legend,
        top=args.top,
        by_block=args.by_block,
        examples=args.examples,
    )


def _as_dict(r: Report) -> dict:
    return {
        "direction": r.direction,
        "verified": r.verified,
        "counts": {kind: dict(r.counts(kind)) for kind in ("constraint", "bus")},
        "premises_expanded": r.premises_expanded,
        "premises_split": r.premises_split,
        "hints_accepted": r.hints_accepted,
        "hints_agreed": r.hints_agreed,
        "hints_rejected": r.hints_rejected,
        "hints_on_retry": r.hints_on_retry,
        "constants_solved": r.constants_solved,
        "pinned": r.pinned,
        "case_splits": r.case_splits,
        "case_split_nodes": r.case_split_nodes,
        "case_split_unsat": r.case_split_unsat,
        "witnesses": [
            {"columns": cols, "witness": w} for cols, w in r.mapping.witnesses
        ],
        "unmapped": sorted(r.mapping.unmapped),
        "unmapped_reasons": dict(sorted(r.mapping.unmapped_reason.items())),
        "obligations": [
            {k: v for k, v in vars(o).items() if k != "key"} for o in r.obligations
        ],
    }


def _print(r: Report, verbose: bool) -> None:
    status = "verified" if r.verified else "NOT verified"
    # One group of rung counts per kind: constraints, then stateless lookups.
    counts = "; ".join(
        f"{label}: " + ", ".join(f"{k} {v}" for k, v in sorted(c.items()))
        for label, c in (
            ("constraints", r.counts("constraint")),
            ("bus", r.counts("bus")),
        )
        if c
    )
    print(
        f"{r.direction}: {status}  ({counts}; {r.premises_expanded} premises expanded, {r.premises_split} split"
        f"; hints {r.hints_accepted} used ({r.hints_agreed} agreed with a pin,"
        f" {r.hints_on_retry} on a retry), {r.hints_rejected} rejected"
        f"; {r.constants_solved} constants solved; {r.pinned} pinned"
        f"; rule C: {r.case_splits} searches, {r.case_split_nodes} values tried,"
        f" {r.case_split_unsat} with no fit)"
    )
    for cols, w in r.mapping.witnesses:
        print(f"  witness  {', '.join(cols)} := {json.dumps(w)}")
    # Unmapped columns, grouped by why: a failed witness search or lookup-only.
    by_reason: dict[str, list[str]] = {}
    for col in sorted(r.mapping.unmapped):
        why = r.mapping.unmapped_reason.get(col, "witness search failed")
        by_reason.setdefault(why, []).append(col)
    for why, cols in by_reason.items():
        print(f"  unmapped ({why}) {', '.join(cols)}")
    for o in r.obligations:
        if verbose or o.rung == "undecided":
            print(f"  {o.rung:<12} {o.name}  {o.detail}")


def _sweep(args, directions) -> int:
    err = Console(stderr=True)
    db = None if args.no_db else SweepDB(args.db or DEFAULT_PATH)
    run_id = None
    if db:
        run_id = db.start_run(args.group, args.label, args.blocks, args.passes, args.root)
    with err.status("sweeping...") as status:

        def progress(block: str, records: list[dict]) -> None:
            status.update(f"swept {block}")
            if args.json:
                for rec in records:
                    print(json.dumps(rec))

        def record(records, reports, before, after) -> None:
            db.add_pair(run_id, records, reports, before, after)

        try:
            data = run_sweep(
                args.group,
                args.blocks,
                directions,
                not args.no_ranges,
                args.root,
                on_block=progress,
                use_hints=not args.no_hints,
                use_constants=not args.no_constants,
                use_one_hot=not args.no_one_hot,
                use_case_split=not args.no_case_split,
                trust_program=not args.no_trust_program,
                use_nowrap_pins=not args.no_nowrap_pins,
                use_lookup_ranges=not args.no_lookup_ranges,
                use_lookup_facts=not args.no_lookup_facts,
                use_table_rung=not args.no_table_rung,
                trust_execution=not args.no_trust_execution,
                use_program_facts=not args.no_program_facts,
                use_recipe_witness=not args.no_recipe_witness,
                passes=args.passes,
                use_integer_bounds=not args.no_integer_bounds,
                use_nonzero_factors=not args.no_nonzero_factors,
                use_range_transfer=not args.no_range_transfer,
                use_query_split=not args.no_query_split,
                use_gated_ranges=not args.no_gated_ranges,
                use_query_split_forks=not args.no_query_split_forks,
                use_case_hull=not args.no_case_hull,
                trust_x0=not args.no_trust_x0,
                on_pair=record if db else None,
            )
        except (ResolveError, FileNotFoundError):
            if db:  # nothing was swept: leave no empty run behind
                db.drop(run_id)
            raise
    if db:
        db.finish(run_id, data["meta"])
        err.print(f"recorded as run {run_id} in {db.path}")
        db.con.close()
    if args.save:
        args.save.write_text(json.dumps(data))
        err.print(f"saved {len(data['steps'])} records to {args.save}")
    if not args.json:
        _display(args, data)
    return 0 if all(s["verified"] for s in data["steps"]) else 1


def _report(args) -> int:
    data = json.loads(args.file.read_text())
    _display(args, data)
    return 0


def _db(args) -> int:
    from . import dbview

    try:
        with SweepDB(args.db or DEFAULT_PATH, create=False) as db:
            if args.db_command == "runs":
                dbview.runs(db, args.limit)
            elif args.db_command == "drop":
                if not db.drop(args.run):
                    raise LookupError(f"no run {args.run} in {db.path}")
                print(f"dropped run {args.run}")
            else:
                f = Filters(
                    pass_=args.pass_,
                    direction=args.direction,
                    block=args.block,
                    pair=args.pair,
                    kind=args.kind,
                    reason=args.reason,
                    shape=args.shape,
                )
                dbview.show(
                    db,
                    args.run,
                    f,
                    vs=args.vs,
                    hints=args.hints,
                    accepted=args.accepted,
                    limit=args.limit,
                    top=args.top,
                )
    except (FileNotFoundError, LookupError) as exc:
        print(f"redesign: {exc}", file=sys.stderr)
        return 2
    return 0


def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    if args.command == "report":
        return _report(args)
    if args.command == "db":
        return _db(args)
    directions = DIRECTIONS if args.direction == "both" else (args.direction,)
    if args.command == "sweep":
        try:
            return _sweep(args, directions)
        except (ResolveError, FileNotFoundError) as exc:
            print(f"redesign: {type(exc).__name__}: {exc}", file=sys.stderr)
            return 2
    try:
        reports = check(
            args.group,
            args.block,
            args.step_from,
            args.step_to,
            directions,
            not args.no_ranges,
            args.root,
            not args.no_hints,
            not args.no_constants,
            not args.no_one_hot,
            not args.no_case_split,
            not args.no_trust_program,
            not args.no_nowrap_pins,
            not args.no_lookup_ranges,
            not args.no_lookup_facts,
            not args.no_table_rung,
            not args.no_trust_execution,
            not args.no_program_facts,
            not args.no_recipe_witness,
            use_integer_bounds=not args.no_integer_bounds,
            use_nonzero_factors=not args.no_nonzero_factors,
            use_range_transfer=not args.no_range_transfer,
            use_query_split=not args.no_query_split,
            use_gated_ranges=not args.no_gated_ranges,
            use_query_split_forks=not args.no_query_split_forks,
            use_case_hull=not args.no_case_hull,
            trust_x0=not args.no_trust_x0,
        )
    except (ResolveError, FileNotFoundError, MissingDefinition) as exc:
        print(f"redesign: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps([_as_dict(r) for r in reports], indent=2))
    else:
        for r in reports:
            _print(r, args.verbose)
    return 0 if all(r.verified for r in reports) else 1


if __name__ == "__main__":
    sys.exit(main())
