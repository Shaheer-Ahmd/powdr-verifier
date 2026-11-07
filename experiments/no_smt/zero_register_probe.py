"""Compare strict solver/memory passes with an explicit RV32 x0 contract.

The default adapter is unchanged. With --assume-rv32-zero-register this
process alone inserts guarded reference facts into the existing table-fact
closure and retries checked hints through its ordinary work list.
"""

from __future__ import annotations

import argparse
import hashlib
import inspect
import json
import sys
from collections import Counter
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from experiments.no_smt.benchmark import NoSMT, summarize
from experiments.no_smt.zero_register import add_zero_register_facts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--assume-rv32-zero-register", action="store_true")
    parser.add_argument("--program-elf", type=Path)
    parser.add_argument("--program-sha256")
    parser.add_argument("--blocks", nargs="*", default=[])
    args = parser.parse_args()
    with NoSMT() as guard:
        from src.redesign import adapter
        from src.redesign.corpus import run_sweep
        from src.redesign.program import ProgramTable

        original = inspect.getsource(adapter._close_lookup_ranges)
        statistics = Counter()

        def facts(solver, reference, activated):
            result = add_zero_register_facts(
                solver, reference, activated, assume_rv32_zero_register=True
            )
            statistics["reference_reads"] += len(result)
            statistics["zero_polynomials"] += sum(len(f.data_slots) for f in result)
            return len(result)

        if args.assume_rv32_zero_register:
            original_closure = adapter._close_lookup_ranges

            def with_zero_register(solver, reference, proxies, activated):
                total = 0
                while True:
                    total += original_closure(solver, reference, proxies, activated)
                    added = facts(solver, reference, activated)
                    total += added
                    if not added:
                        return total
                    solver.propagate()

            adapter._close_lookup_ranges = with_zero_register
        program = (
            ProgramTable.from_elf(args.program_elf, args.program_sha256)
            if args.program_elf
            else None
        )
        data = run_sweep(
            "keccak",
            args.blocks,
            passes=("solver", "memory"),
            include_stateful=True,
            program_table=program,
            on_block=lambda block, records: print(
                block,
                sum(r["verified"] for r in records),
                "/",
                len(records),
                flush=True,
            ),
        )
        data["meta"].update(
            assume_rv32_zero_register=args.assume_rv32_zero_register,
            architectural_assumption=(
                "standard RV32 register AS1 bytes0..3 start zero and never receive fresh writes"
                if args.assume_rv32_zero_register
                else None
            ),
            adapter_closure_sha256=hashlib.sha256(original.encode()).hexdigest(),
            smt_calls=0,
            forbidden_attempts=guard.blocked,
            zero_register_facts=dict(statistics),
        )
        data["summary"] = summarize(data)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(data))
        print(json.dumps(data["summary"], indent=2))


if __name__ == "__main__":
    main()
