"""Checks that full discharge includes traffic and active-row side conditions."""

from copy import deepcopy

from src.redesign.check import check, check_step
from src.redesign.circuit import Circuit
from src.redesign.validity import active_selector


def circuit(label, constraints=(), buses=(), derived=()):
    return Circuit.from_machine(
        label,
        {
            "constraints": list(constraints),
            "bus_interactions": list(buses),
            "derived_columns": list(derived),
        },
    )


def bus(mult, *args, id=1):
    return {"id": id, "mult": mult, "args": list(args)}


def test_unchanged_stateful_traffic_is_checked():
    before = circuit("b", buses=[bus(1, "x")])
    after = deepcopy(before)
    after.label = "a"
    reports = check_step(before, after, {}, include_stateful=True)
    assert all(r.verified for r in reports)
    assert all(any(o.kind == "stateful" for o in r.obligations) for r in reports)


def test_traffic_change_is_caught_even_when_all_constraints_pass():
    before = circuit("b", [["x", "-", "x"]], [bus(1, "x")])
    after = circuit("a", before.constraints, [bus(2, "x")])
    assert all(r.verified for r in check_step(before, after, {}))
    reports = check_step(before, after, {}, include_stateful=True)
    assert all(not r.verified for r in reports)
    assert all(
        any(o.reason == "stateful: traffic differs" for o in r.obligations)
        for r in reports
    )


def test_exact_cancelling_memory_pairs_after_checked_substitution():
    before = circuit("b", [["x", "-", "y"]], [bus(-1, "x"), bus(1, "y")])
    after = circuit("a", [["x", "-", "x"]])
    reports = check_step(before, after, {"y": "x"}, include_stateful=True)
    assert all(r.verified for r in reports)


def test_unknown_buses_are_checked_as_stateful():
    before = circuit("b", [["x", "-", "x"]], [bus(1, "x", id=999)])
    after = circuit("a", before.constraints)
    reports = check_step(before, after, {}, include_stateful=True)
    assert all(not r.verified for r in reports)


def test_zero_traffic_does_not_require_an_unused_column_witness():
    before = circuit("b", buses=[bus(0, "unused")])
    after = circuit("a")
    assert all(r.verified for r in check_step(before, after, {}, include_stateful=True))


def active_machine(*, zero_ok=True, inactive_ok=True, boolean=True):
    v = "is_valid@1"
    constraints = [[v, "*", [v, "-", 1]]] if boolean else [[v, "-", v]]
    if not zero_ok:
        constraints.append(["x", "-", 1])
    return circuit("a", constraints, [bus(v if inactive_ok else 1, "x")])


def test_active_selector_requires_all_three_side_conditions():
    before = circuit("b")
    for edit in ({"zero_ok": False}, {"inactive_ok": False}, {"boolean": False}):
        validity = active_selector(before, active_machine(**edit))
        assert validity is not None and not validity.checked
        (r,) = check_step(before, active_machine(**edit), {}, directions=("soundness",))
        assert not r.verified


def test_instance_selectors_are_never_promoted_to_interface_assumptions():
    assert (
        active_selector(circuit("b"), circuit("a", [["is_valid_3@1", "-", 1]])) is None
    )


def test_real_final_step_has_both_directions_and_io_discharged():
    reports = check("keccak", "2099512", "039", "040", include_stateful=True)
    assert all(r.verified for r in reports)
    soundness = reports[1]
    assert sum(o.rung == "active-selector" for o in soundness.obligations) == 3
    assert soundness.counts("stateful")["traffic-equality"] > 0


def test_lookup_range_subsumption_is_directional():
    x = "x"
    ref = circuit("b", buses=[bus(1, x, 8, id=3)])
    wider = circuit("a", buses=[bus(1, x, 9, id=3)])
    narrower = circuit("a", buses=[bus(1, x, 7, id=3)])
    (good,) = check_step(ref, wider, {}, directions=("completeness",))
    (bad,) = check_step(ref, narrower, {}, directions=("completeness",))
    assert good.verified and good.counts("bus")["lookup-range"] == 1
    assert not bad.verified


def test_conditional_reference_lookup_does_not_give_unconditional_range():
    ref = circuit("b", buses=[bus("gate", "x", 8, id=3)])
    cand = circuit("a", buses=[bus(1, "x", 9, id=3)])
    (r,) = check_step(ref, cand, {}, directions=("completeness",))
    assert not r.verified


def test_byte_bounds_do_not_prove_general_xor():
    ref = circuit("b", buses=[bus(1, "x", "y", 0, 0, id=6), bus(1, "z", 8, id=3)])
    cand = circuit("a", buses=[bus(1, "x", "y", "z", 1, id=6)])
    (r,) = check_step(ref, cand, {}, directions=("completeness",))
    assert not r.verified


def test_strict_reports_store_stateful_and_selector_obligations(tmp_path):
    from src.redesign.circuit import load_step
    from src.redesign.corpus import _record
    from src.redesign.db import SweepDB

    before, after = (load_step("keccak", "2099512", s) for s in ("039", "040"))
    reports = check("keccak", "2099512", "039", "040", include_stateful=True)
    base = {
        "block": "2099512",
        "pair": "039->040",
        "before": before.label,
        "after": after.label,
        "pass": "final",
    }
    with SweepDB(tmp_path / "strict.db") as db:
        run = db.start_run("keccak")
        records = [_record(base, r) for r in reports]
        db.add_pair(run, records, reports, before, after)
        rows = db.query("SELECT * FROM steps WHERE run_id = ?", (run,))
        assert all(row["verified"] and row["stateful_verdicts"] for row in rows)
        assert sum(row["obligations"] for row in rows) == sum(
            len(r.obligations) for r in reports
        )
        assert not db.query("SELECT * FROM undecided")
