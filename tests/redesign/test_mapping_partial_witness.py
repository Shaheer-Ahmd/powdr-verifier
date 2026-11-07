"""Stronger source facts must not lose merged inverse witnesses."""

import pytest

from src.polysolver import Implied, PolySolver, VarTable
from src.redesign.circuit import Circuit
from src.redesign.mapping import _partial_witness, soundness_mapping


def machine(label, constraints):
    return Circuit.from_machine(
        label, {"constraints": constraints, "bus_interactions": []}
    )


def test_one_vanished_coefficient_gets_zero_and_remaining_witness_is_checked():
    reference = machine("reference", ["b", [["f", "*", "a"], "+", ["cmp", "-", 1]]])
    target = [[["a", "*", "i"], "+", ["b", "*", "j"]], "+", ["cmp", "-", 1]]
    candidate = machine("candidate", [target])
    solver = PolySolver(VarTable(), reference.columns)
    for index, expression in enumerate(reference.constraints):
        solver.add_premise(expression, f"reference:c{index}")
    solver.add_solved("b", 0, "checked-zero")
    mapping = soundness_mapping(reference, candidate, {}, solver)
    assert not mapping.unmapped
    assert mapping.defs == {"i": "f", "j": 0}
    assert isinstance(solver.implies(target, solver.make_defs(mapping.defs)), Implied)


def test_all_vanished_coefficients_still_require_the_constant_target():
    reference = machine("reference", ["a", ["cmp", "-", 1]])
    target = [["a", "*", "i"], "+", ["cmp", "-", 1]]
    candidate = machine("candidate", [target])
    solver = PolySolver(VarTable(), reference.columns, constants=True)
    for index, expression in enumerate(reference.constraints):
        solver.add_premise(expression, f"reference:c{index}")
    solver.propagate()
    mapping = soundness_mapping(reference, candidate, {}, solver)
    assert mapping.defs["i"] == 0 and not mapping.unmapped
    # Same eliminated coefficient with a nonzero residual must stay unmapped.
    bad = [["a", "*", "i"], "+", "cmp"]
    mapping = soundness_mapping(reference, machine("bad", [bad]), {}, solver)
    assert mapping.unmapped == {"i"}


def test_vanished_in_one_target_is_not_assumed_absent_from_every_target():
    solver = PolySolver(VarTable(), ["a", "f"])
    targets = [["a", "*", "i"], ["j", "-", 1]]
    solver.add_premise(["a", "*", "f"], "reference:merged")
    assert _partial_witness(solver, {}, {"i", "j"}, targets, ["f"]) is None


@pytest.mark.parametrize(
    "block",
    ["2103324", "2103880", "2105000", "2105076", "2105108", "2105468", "2105476"],
)
def test_real_source_read_normalizations_keep_all_rule_based_soundness_witnesses(block):
    from src.redesign.check import check

    (report,) = check(
        "keccak", block, "008", "009", directions=["soundness"], interface_model=True
    )
    assert report.verified, [
        (o.name, o.reason) for o in report.obligations if o.rung == "undecided"
    ]
    assert not report.mapping.unmapped
