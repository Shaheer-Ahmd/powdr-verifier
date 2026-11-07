"""Compare two guarded measurements with identical inputs and audit policy."""

from __future__ import annotations

import argparse
import json
from collections import defaultdict
from pathlib import Path


def compare(before, after, *, without_program=False):
    for data in (before, after):
        meta = data["meta"]
        if (
            not meta.get("stateful_traffic")
            or meta.get("smt_calls") != 0
            or meta.get("forbidden_attempts") != 0
        ):
            raise ValueError(
                "comparison requires full-scope guarded measurements with zero SMT calls"
            )
    for key in ("group", "inputs_sha256", "audit_sha256", "program_sha256"):
        if before["meta"].get(key) != after["meta"].get(key):
            raise ValueError(f"measurements differ in {key}")

    def pairs(data):
        out = defaultdict(list)
        for row in data["steps"]:
            out[row["block"], row["pair"]].append(row)
        return out

    old, new = pairs(before), pairs(after)
    if old.keys() != new.keys():
        raise ValueError("measurements contain different pass instances")
    field = "verified_without_program" if without_program else "verified"
    gained, lost = [], []
    table = defaultdict(lambda: {"total": 0, "before": 0, "after": 0})
    for key in sorted(old):
        a, b = old[key], new[key]
        if (
            {r["direction"] for r in a} != {"completeness", "soundness"}
            or len(a) != 2
            or len(b) != 2
        ):
            raise ValueError("every pass needs both directions")
        was, now = all(r[field] for r in a), all(r[field] for r in b)
        row = {"block": key[0], "pair": key[1], "pass": b[0]["pass"]}
        if now and not was:
            gained.append(row)
        if was and not now:
            lost.append(row)
        counts = table[row["pass"]]
        counts["total"] += 1
        counts["before"] += was
        counts["after"] += now
    return {
        "scope": "both directions, algebraic constraints, stateless lookups and stateful traffic",
        "program": None if without_program else after["meta"].get("program_sha256"),
        "total": len(old),
        "before": sum(r["before"] for r in table.values()),
        "after": sum(r["after"] for r in table.values()),
        "gained": len(gained),
        "regressed": len(lost),
        "by_pass": dict(sorted(table.items())),
        "newly_discharged": gained,
        "no_longer_discharged": lost,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    before, after = (json.loads(p.read_text()) for p in (args.before, args.after))
    result = {
        "default": compare(before, after, without_program=True),
        "explicit_program": compare(before, after),
    }
    result["measurements"] = {"baseline": before["meta"], "experiment": after["meta"]}
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(
        json.dumps(
            {
                k: {
                    f: v[f] for f in ("total", "before", "after", "gained", "regressed")
                }
                for k, v in result.items()
                if k in ("default", "explicit_program")
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
