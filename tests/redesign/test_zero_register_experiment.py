"""The architectural x0 experiment requires an explicit contract and proofs."""

import pytest

from experiments.no_smt.zero_register import add_zero_register_facts
from src.polysolver import Implied, PolySolver, Unknown, VarTable
from src.redesign.circuit import Circuit


def setup(
    *,
    mult=-1,
    address_space=1,
    pointer=0,
    data=("a", "b", "c", "d"),
    constraints=(),
    bus=1,
):
    ref = Circuit.from_machine(
        "ref",
        {
            "constraints": list(constraints),
            "bus_interactions": [
                {
                    "id": bus,
                    "mult": mult,
                    "args": [address_space, pointer, *data, "timestamp"],
                }
            ],
        },
    )
    solver = PolySolver(VarTable(), ref.columns)
    for i, constraint in enumerate(ref.constraints):
        solver.add_premise(constraint, f"p{i}")
    return ref, solver


def test_no_architectural_contract_means_no_new_reference_fact():
    ref, solver = setup()
    assert not add_zero_register_facts(solver, ref, set())
    assert isinstance(solver.implies("a"), Unknown)


def test_four_byte_zero_read_is_guarded_and_provenance_names_the_assumption():
    ref, solver = setup(mult=2013265920)
    activated = set()
    facts = add_zero_register_facts(
        solver, ref, activated, assume_rv32_zero_register=True
    )
    assert len(facts) == 1 and facts[0].data_slots == (2, 3, 4, 5)
    assert all(isinstance(solver.implies(x), Implied) for x in "abcd")
    assert all("RV32_ZERO_REGISTER" in tag for tag in solver.implies("a").solved)
    assert not add_zero_register_facts(
        solver, ref, activated, assume_rv32_zero_register=True
    )


@pytest.mark.parametrize(
    "edit",
    [
        {"mult": 1},
        {"mult": 0},
        {"mult": "gate"},
        {"address_space": 2},
        {"address_space": "space"},
        {"pointer": 4},
        {"pointer": "pointer"},
        {"bus": 999},
        {"data": tuple(f"d{i}" for i in range(8))},
    ],
)
def test_sends_unknown_guards_other_addresses_and_wide_reads_are_excluded(edit):
    ref, solver = setup(**edit)
    assert not add_zero_register_facts(
        solver, ref, set(), assume_rv32_zero_register=True
    )


def test_guards_may_be_proved_algebraically_without_column_name_heuristics():
    ref, solver = setup(
        mult="m",
        address_space="s",
        pointer=["x", "-", "y"],
        constraints=[["m", "+", 1], ["s", "-", 1], ["x", "-", "y"]],
    )
    facts = add_zero_register_facts(solver, ref, set(), assume_rv32_zero_register=True)
    assert len(facts) == 1 and "p2" in facts[0].tag
    assert all(isinstance(solver.implies(x), Implied) for x in "abcd")


def test_data_expressions_become_zero_polynomials_instead_of_guessed_values():
    ref, solver = setup(data=(["a", "+", "b"], 0, 0, 0))
    add_zero_register_facts(solver, ref, set(), assume_rv32_zero_register=True)
    assert isinstance(solver.implies(["a", "+", "b"]), Implied)
    assert isinstance(solver.implies("a"), Unknown)
