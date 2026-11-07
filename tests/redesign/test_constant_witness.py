"""Dropped-column witness proposals must satisfy every incident obligation."""

import pytest

from src.polysolver import BABYBEAR, Opaque
from src.redesign.check import check, check_step
from src.redesign.circuit import Circuit


def _soundness(constraints=(), buses=(), derived=(), after=None):
    before = Circuit.from_machine(
        "before",
        {
            "constraints": list(constraints),
            "bus_interactions": list(buses),
            "derived_columns": list(derived),
        },
    )
    ref = Circuit.from_machine(
        "after", after or {"constraints": [], "bus_interactions": []}
    )
    return check_step(before, ref, {}, directions=("soundness",))[0]


def _lookup(value, bits, *, bus=3, mult=1):
    return {"id": bus, "mult": mult, "args": [value, bits]}


def test_affine_timestamp_witness_satisfies_both_limbs():
    high = [[[4, "-", "low"], "*", pow(2**17, -1, BABYBEAR)], "-", 0]
    report = _soundness(buses=[_lookup("low", 17), _lookup(high, 12)])
    assert report.mapping.defs["low"] == 4
    assert report.mapping.source["low"] == "lookup-only root"
    assert report.verified
    assert report.counts("bus") == {"evaluated": 2}


def test_conflicting_range_checks_do_not_accept_one_limb_only():
    report = _soundness(buses=[_lookup("x", 0), _lookup(["x", "-", 1], 0)])
    assert report.mapping.unmapped == {"x"}
    assert not report.verified


def test_symbolic_affine_coefficient_is_not_guessed():
    after = {"constraints": [["a", "-", "b"]], "bus_interactions": []}
    report = _soundness(buses=[_lookup(["a", "*", "x"], 8)], after=after)
    # x := 0 is a valid witness even with a symbolic coefficient.
    assert report.mapping.defs["x"] == 0
    assert report.verified
    report = _soundness(buses=[_lookup([["a", "*", "x"], "+", 300], 8)], after=after)
    assert report.mapping.unmapped == {"x"}
    assert not report.verified


@pytest.mark.parametrize("bus", [0, 1, 2, 7, 999])
def test_no_witness_from_unchecked_stateful_or_unknown_table(bus):
    report = _soundness(
        constraints=[["x", "*", ["x", "-", 1]]],
        buses=[_lookup("x", 8, bus=bus)],
        derived=[["x", {"IfEqZero": ["unused", 0, 1]}]],
    )
    # Opaque recipes stay opaque unless all obligations can be checked.
    assert isinstance(report.mapping.defs["x"], Opaque)
    assert report.mapping.source["x"] == "derived"
    assert not report.verified


def test_inactive_lookup_needs_no_table_semantics():
    report = _soundness(buses=[_lookup("x", 300, bus=2, mult=0)])
    assert report.mapping.defs["x"] == 0
    assert report.verified
    assert report.counts("bus") == {"trivial": 1}


def test_opaque_boolean_recipe_can_use_checked_zero_witness():
    report = _soundness(
        constraints=[["marker", "*", ["marker", "-", 1]]],
        derived=[["marker", {"IfEqZero": ["unavailable", 0, 1]}]],
    )
    assert report.mapping.defs["marker"] == 0
    assert report.mapping.source["marker"] == "constant witness"
    assert report.verified


def test_constant_witness_checks_every_algebraic_constraint():
    report = _soundness(
        constraints=[["marker", "*", ["marker", "-", 1]], ["marker", "-", 2]],
        derived=[["marker", {"IfEqZero": ["unavailable", 0, 1]}]],
    )
    assert isinstance(report.mapping.defs["marker"], Opaque)
    assert not report.verified


def test_opaque_recipe_not_changed_in_completeness():
    before = Circuit.from_machine(
        "b", {"constraints": [["a", "-", 1]], "bus_interactions": []}
    )
    after = Circuit.from_machine(
        "a",
        {
            "constraints": [["marker", "*", ["marker", "-", 1]]],
            "bus_interactions": [],
            "derived_columns": [["marker", {"IfEqZero": ["a", 0, 1]}]],
        },
    )
    report = check_step(before, after, {}, directions=("completeness",))[0]
    assert isinstance(report.mapping.defs["marker"], Opaque)
    assert not report.verified


def test_uniform_fallback_recovers_renamed_column_without_sum_shape():
    report = _soundness(
        constraints=[["inv", "-", "c"]],
        after={"constraints": [["g", "-", "c"]], "bus_interactions": []},
    )
    assert report.mapping.defs["inv"] == "g"
    assert report.verified


def test_real_timestamp_columns_no_longer_unmapped():
    report = check("keccak", "2099512", "035", "036", directions=("soundness",))[0]
    assert not report.mapping.unmapped
    assert "lookup-only root" in report.mapping.source.values()
    assert not any(o.reason == "lookup-only column" for o in report.obligations)


@pytest.mark.parametrize("block", ["2104736", "2106368"])
def test_real_disconnected_boolean_markers_have_constant_witnesses(block):
    report = check("keccak", block, "016", "017", directions=("soundness",))[0]
    assert not report.mapping.unmapped
    assert any(
        source == "constant witness" for source in report.mapping.source.values()
    )
    assert not any(o.reason == "opaque IfEqZero" for o in report.obligations)
