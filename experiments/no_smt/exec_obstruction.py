"""Show why a two-instruction exec_bus chain needs a temporal rely contract.

This is a structural polynomial check. It neither establishes satisfiability
nor adds a temporal premise to any solver. If the original circuit has a
model, its independent clock-translation symmetry prevents the added chain
equality from holding in every model of its algebraic/stateless constraints.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from src.polysolver import BABYBEAR, poly
from src.redesign.circuit import load_step, substitute


def clock_translation_witness(root: Path | None = None) -> dict:
    before = load_step("keccak", "2099544", "000", root)
    bridge = [b for b in before.bus_interactions if b["id"] == 0]
    if len(bridge) != 4 or any(len(b["args"]) != 2 for b in bridge):
        raise ValueError("expected the two-ADDI instruction example")
    clocks = sorted(
        v
        for v in before.columns
        if "prev_timestamp_1@" in v or "from_state__timestamp_1@" in v
    )
    if len(clocks) != 4 or bridge[2]["args"][1] not in clocks:
        raise ValueError("the example's timestamp layout changed")
    shift = 7
    mapping = {v: [v, "+", shift] for v in clocks}

    def difference(e):
        return poly.expand([substitute(e, mapping), "-", e], poly.var_poly, BABYBEAR)

    # The clocks' difference limbs are deliberately not shifted: every
    # timestamp-minus-previous-timestamp difference stays the same.
    assert all(not difference(c) for c in before.constraints)
    assert all(
        not difference(e) for bi in before.stateless for e in [bi["mult"], *bi["args"]]
    )
    chain = [bridge[2]["args"][1], "-", bridge[1]["args"][1]]
    assert difference(chain) == {(): shift}
    return {
        "block": "2099544",
        "pair": "000->001",
        "translated_clocks": clocks,
        "translation": shift,
        "algebraic_constraints_preserved": len(before.constraints),
        "stateless_interactions_preserved": len(before.stateless),
        "required_internal_timestamp_equality": chain,
        "equality_changes_by_nonzero_constant": shift,
        "smt_calls": 0,
        "temporal_assumptions_added": 0,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, help="explicit dump directory")
    args = parser.parse_args()
    print(json.dumps(clock_translation_witness(args.root), indent=2))
