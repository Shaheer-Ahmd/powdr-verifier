"""Quotient recipes retain the same witness role in the circuit adapter."""

import pytest

from src.polysolver import Opaque, Quotient
from src.redesign.check import check, check_step
from src.redesign.circuit import Circuit


@pytest.mark.parametrize(
    "block,start,end",
    [("2106332", "008", "009"), ("2100224", "047", "048"), ("2103472", "047", "048")],
)
def test_free_variable_merges_close_both_directions(block, start, end):
    reports = check("keccak", block, start, end, include_stateful=True)
    assert all(r.verified for r in reports)
    assert reports[0].counts()["quotient-split"] == 1


def test_nonflat_recipe_remains_opaque_instead_of_becoming_a_premise():
    before = Circuit.from_machine(
        "b", {"constraints": [["x", "-", 1]], "bus_interactions": []}
    )
    after = Circuit.from_machine(
        "a",
        {
            "constraints": [["f", "-", 1]],
            "bus_interactions": [],
            "derived_columns": [["f", {"QuotientOrZero": ["missing", "x"]}]],
        },
    )
    report = check_step(before, after, {}, directions=("completeness",))[0]
    assert isinstance(report.mapping.defs["f"], Opaque)
    assert not isinstance(report.mapping.defs["f"], Quotient)
    assert not report.verified


def test_nested_recipe_stays_opaque():
    before = Circuit.from_machine(
        "b", {"constraints": [["x", "-", 1]], "bus_interactions": []}
    )
    after = Circuit.from_machine(
        "a",
        {
            "constraints": [["f", "-", 1]],
            "bus_interactions": [],
            "derived_columns": [
                ["f", {"QuotientOrZero": [{"IfEqZero": ["x", 0, 1]}, "x"]}]
            ],
        },
    )
    report = check_step(before, after, {}, directions=("completeness",))[0]
    assert isinstance(report.mapping.defs["f"], Opaque)
    assert not isinstance(report.mapping.defs["f"], Quotient)
    assert not report.verified
