"""Symbolic lookup relations need byte bounds and checked gate transfer."""

import pytest

from src.polysolver import VarTable
from src.redesign.adapter import reference_solver
from src.redesign.circuit import Circuit
from src.redesign.lookup_rows import LookupRows


def reference(buses, constraints=()):
    ref = Circuit.from_machine(
        "ref", {"constraints": list(constraints), "bus_interactions": list(buses)}
    )
    solver = reference_solver(VarTable(), ref)
    return solver, LookupRows(solver, ref)


def range_check(value, bits=8, mult=1):
    return {"id": 3, "mult": mult, "args": [value, bits]}


@pytest.mark.parametrize("mask", [0, 255])
def test_xor_identity_from_proved_byte_interval(mask):
    s, rows = reference([range_check("x")])
    rhs = "x" if mask == 0 else [255, "-", "x"]
    proof = rows.prove({"id": 6, "mult": 1, "args": ["x", mask, rhs, 1]})
    assert proof is not None and proof.rung == "lookup-identity"
    assert any("lookup-range:b0" in t or "ref:b0" in t for t in proof.support)
    assert s.solved_accepted == 0


def test_identity_rejects_a_nonbyte_or_wrong_result():
    _, rows = reference([range_check("x", 9)])
    assert rows.prove({"id": 6, "mult": 1, "args": ["x", 0, "x", 1]}) is None
    _, rows = reference([range_check("x")])
    assert (
        rows.prove({"id": 6, "mult": 1, "args": ["x", 255, [254, "-", "x"], 1]}) is None
    )


def test_complement_interval_can_satisfy_a_range_table():
    _, rows = reference([range_check("x")])
    assert rows.prove(range_check([255, "-", "x"])) is not None
    assert rows.prove(range_check([256, "+", "x"])) is None
    assert rows.prove(range_check([-1, "-", "x"])) is None


@pytest.mark.parametrize("mult", ["gate", [3, "*", "gate"], ["gate", "*", "other"]])
def test_same_or_stronger_candidate_gate_transfers_reference_byte_bound(mult):
    # An extra reference lookup declares 'other' without asserting a range
    # for it. No fact about its value is needed for product !=0 => gate !=0.
    _, rows = reference([range_check("x", mult="gate"), range_check("other", mult=0)])
    proof = rows.prove({"id": 6, "mult": mult, "args": ["x", 255, [255, "-", "x"], 1]})
    assert proof is not None and "ref:b0" in proof.support


def test_unrelated_or_weaker_candidate_gate_cannot_transfer_bound():
    _, rows = reference([range_check("x", mult="gate"), range_check("other", mult=0)])
    assert rows.prove({"id": 6, "mult": "other", "args": ["x", 0, "x", 1]}) is None
    _, rows = reference([range_check("x", mult=["gate", "*", "other"])])
    assert rows.prove({"id": 6, "mult": "gate", "args": ["x", 0, "x", 1]}) is None


def test_checked_gate_equality_uses_reference_algebraic_premise():
    _, rows = reference([range_check("x", mult="gate")], [["gate", "-", "other"]])
    proof = rows.prove({"id": 6, "mult": "other", "args": ["x", 0, "x", 1]})
    assert proof is not None
    assert "ref:b0" in proof.support and "ref:c0" in proof.support


def test_range_under_a_shared_gate_and_candidate_definition():
    s, rows = reference([range_check("x", mult="gate")])
    defs = s.make_defs({"new": "x"})
    proof = rows.prove(range_check("new", 9, mult=[2, "*", "gate"]), defs)
    assert proof is not None and "ref:b0" in proof.support


def test_unknown_opcode_and_program_rows_are_not_decided():
    _, rows = reference([range_check("x")])
    assert rows.prove({"id": 6, "mult": 1, "args": ["x", 0, "x", 2]}) is None
    assert rows.prove({"id": 2, "mult": 1, "args": [1, 0, 0]}) is None


def test_boolean_affine_expression_satisfies_a_one_bit_lookup():
    expression = [[7, "*", "x"], "-", [13, "*", "y"]]
    _, rows = reference([], [[expression, "*", [expression, "-", 1]]])
    proof = rows.prove(range_check(expression, 1))
    assert proof is not None and "ref:c0" in proof.support
    assert rows.prove(range_check(expression, 0)) is None


def test_two_bit_expression_is_not_mistaken_for_a_boolean():
    expression = [[7, "*", "x"], "-", [13, "*", "y"]]
    _, rows = reference([], [[expression, "*", [expression, "-", 2]]])
    assert rows.prove(range_check(expression, 1)) is None
