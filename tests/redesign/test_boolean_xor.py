"""XOR on proved bits has the exact polynomial x+y-2xy."""

from itertools import product

import pytest

from src.polysolver import Implied, Unknown, VarTable
from src.redesign.adapter import reference_solver
from src.redesign.check import check
from src.redesign.circuit import Circuit
from src.redesign.lookup_rows import LookupRows


def _boolean(name):
    return [name, "*", [name, "-", 1]]


def _xor_polynomial(x, y):
    return [[x, "+", y], "-", [[2, "*", x], "*", y]]


def _reference(constraints=(), buses=()):
    circuit = Circuit.from_machine(
        "ref", {"constraints": list(constraints), "bus_interactions": list(buses)}
    )
    return circuit, reference_solver(VarTable(), circuit)


def test_active_reference_xor_on_bits_contributes_a_checked_polynomial_alias():
    ref, solver = _reference(
        [_boolean("x"), _boolean("y")],
        [{"id": 6, "mult": 1, "args": ["x", "y", "z", 1]}],
    )
    result = solver.implies_equal("z", _xor_polynomial("x", "y"))
    assert isinstance(result, Implied)
    assert any("boolean-xor" in tag for tag in result.solved + result.premises)
    for premise in solver._premises:
        if "boolean-xor" in premise.tag:
            assert "ref:c0" in premise.tag and "ref:c1" in premise.tag
    assert solver.solved_accepted == solver.solved_rejected == 0
    assert not solver.solved_log
    for x, y in product((0, 1), repeat=2):
        assert x ^ y == x + y - 2 * x * y


@pytest.mark.parametrize(
    "mult,op,boolean_x", [("gate", 1, True), (1, "opcode", True), (1, 1, False)]
)
def test_adapter_requires_both_bit_inputs_activity_and_xor_opcode(mult, op, boolean_x):
    constraints = [_boolean("y")]
    if boolean_x:
        constraints.append(_boolean("x"))
    _, solver = _reference(
        constraints, [{"id": 6, "mult": mult, "args": ["x", "y", "z", op]}]
    )
    assert isinstance(solver.implies_equal("z", _xor_polynomial("x", "y")), Unknown)
    if not boolean_x:
        # A valid byte XOR row outside the bits has a different polynomial.
        assert 2 ^ 1 != 2 + 1 - 2 * 2 * 1


def test_candidate_boolean_xor_relation_is_checked_and_wrong_output_declines():
    rhs = _xor_polynomial("x", "y")
    ref, solver = _reference([_boolean("x"), _boolean("y"), ["z", "-", rhs]])
    rows = LookupRows(solver, ref)
    assert rows.prove({"id": 6, "mult": 1, "args": ["x", "y", "z", 1]}) is not None
    assert (
        rows.prove({"id": 6, "mult": 1, "args": ["x", "y", ["z", "+", 1], 1]}) is None
    )


def test_conditional_bit_bounds_transfer_only_to_a_stronger_candidate_gate():
    rhs = _xor_polynomial("x", "y")
    ref, solver = _reference(
        [["z", "-", rhs]],
        [
            {"id": 3, "mult": "gate", "args": ["x", 1]},
            {"id": 3, "mult": "gate", "args": ["y", 1]},
        ],
    )
    rows = LookupRows(solver, ref)
    same_gate = {"id": 6, "mult": [2, "*", "gate"], "args": ["x", "y", "z", 1]}
    assert rows.prove(same_gate) is not None
    assert rows.prove({**same_gate, "mult": 1}) is None


def test_real_low_degree_boolean_xor_pass_is_fully_discharged_with_traffic():
    reports = check("keccak", "2104736", "022", "023", include_stateful=True)
    assert all(r.verified for r in reports)
    assert reports[1].counts()["lookup-identity"] == 1
