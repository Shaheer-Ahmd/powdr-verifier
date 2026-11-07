"""Only active reference lookups contribute range facts to the algebraic solver."""

import pytest

from src.polysolver import Implied, Unknown, VarTable
from src.redesign.adapter import reference_solver
from src.redesign.circuit import Circuit, byte_ranges


def circuit(constraints=(), buses=()):
    return Circuit.from_machine(
        "ref", {"constraints": list(constraints), "bus_interactions": list(buses)}
    )


def test_affine_lookup_argument_gets_a_fresh_ranged_proxy():
    ref = circuit(
        buses=[
            {"id": 3, "mult": 1, "args": ["low", 8]},
            {
                "id": 3,
                "mult": 1,
                "args": [[[513, "-", "low"], "*", pow(256, -1, 2013265921)], 8],
            },
        ],
    )
    s = reference_solver(VarTable(), ref)
    assert isinstance(s.implies(["low", "-", 1]), Implied)
    assert s.declared != frozenset(s.table.var(x) for x in ref.columns)


def test_gated_lookup_without_a_proved_active_gate_gives_no_range():
    ref = circuit(
        [["x", "+", [256, "*", "y"]], "-", 513],
        [
            {"id": 3, "mult": "gate", "args": ["x", 8]},
            {"id": 3, "mult": 1, "args": ["y", 8]},
        ],
    )
    s = reference_solver(VarTable(), ref)
    assert isinstance(s.implies(["x", "-", 1]), Unknown)


def test_bitwise_op_zero_ranges_only_bytes_and_pins_unused_output_zero():
    ref = circuit(buses=[{"id": 6, "mult": 1, "args": ["x", "y", "z", 0]}])
    s = reference_solver(VarTable(), ref)
    assert isinstance(s.implies("z"), Implied)
    assert s._domains[s.table.var("x")].hi == 255
    assert s._domains[s.table.var("y")].hi == 255


def test_zero_multiplicity_unknown_width_and_program_table_are_skipped():
    ref = circuit(
        buses=[
            {"id": 3, "mult": 0, "args": ["x", 8]},
            {"id": 3, "mult": 1, "args": ["y", "width"]},
            {"id": 2, "mult": 1, "args": ["z", 8]},
        ]
    )
    s = reference_solver(VarTable(), ref)
    assert not s._domains


def test_no_ranges_switch_skips_lookup_facts():
    ref = circuit(buses=[{"id": 6, "mult": 1, "args": ["x", "y", "z", 0]}])
    s = reference_solver(VarTable(), ref, use_ranges=False)
    assert isinstance(s.implies("z"), Unknown)


def test_caller_checked_active_selector_is_applied_before_lookup_extraction():
    ref = circuit(buses=[{"id": 3, "mult": "valid", "args": ["x", 8]}])
    s = reference_solver(VarTable(), ref, active_selector="valid")
    assert s._domains[s.table.var("x")].hi == 255


def test_later_hint_activates_a_lookup_and_retries_without_duplicate_logs():
    ref = circuit(
        [
            ["gate", "-", [[["a", "-", "b"], "*", "c"], "+", 1]],
            ["a", "-", "b"],
            [["x", "+", [256, "*", "y"]], "-", 513],
        ],
        [
            {"id": 3, "mult": "gate", "args": ["x", 8]},
            {"id": 3, "mult": 1, "args": ["y", 8]},
        ],
    )
    s = reference_solver(VarTable(), ref, hints=[("x", 1), ("a", "b")])
    assert isinstance(s.implies(["x", "-", 1]), Implied)
    assert s.solved_accepted == 2
    assert s.solved_rejected == 0
    assert s.solved_on_retry >= 1
    assert len(s.solved_log) == 2


@pytest.mark.parametrize("mask", [0, 255])
@pytest.mark.parametrize("side", [0, 1])
def test_xor_zero_and_all_ones_are_checked_reference_aliases(mask, side):
    args = ["y", "y", "z", 1]
    args[side] = mask
    ref = circuit(buses=[{"id": 6, "mult": 1, "args": args}])
    s = reference_solver(VarTable(), ref)
    rhs = "y" if mask == 0 else [255, "-", "y"]
    assert s.normal_form("z") == s.normal_form(rhs)
    verdict = s.implies_equal("z", rhs)
    assert isinstance(verdict, Implied)
    assert any("lookup-range:b0:xor" in tag for tag in verdict.solved)
    # Table identities use the equation checker, but are not powdr hints.
    assert s.solved_accepted == s.solved_rejected == 0
    assert not s.solved_log
    for y in range(256):
        assert y ^ mask == (y if mask == 0 else 255 - y)


@pytest.mark.parametrize(
    "args,mult",
    [([1, "y", "z", 1], 1), ([0, "y", "z", 1], "gate"), ([0, "y", "z", "op"], 1)],
)
def test_xor_alias_declines_other_masks_and_unproved_activity_or_opcode(args, mult):
    s = reference_solver(
        VarTable(), circuit(buses=[{"id": 6, "mult": mult, "args": args}])
    )
    assert isinstance(s.implies_equal("z", "y"), Unknown)


def test_algebraically_proved_nonzero_gate_activates_lookup_without_trusting_hints():
    ref = circuit(
        [["gate", "-", ["a", "-", "b"]], [["a", "-", "b"], "-", 1]],
        [{"id": 6, "mult": "gate", "args": [255, "y", "z", 1]}],
    )
    s = reference_solver(VarTable(), ref)
    assert s.normal_form("z") == s.normal_form([255, "-", "y"])


@pytest.mark.parametrize(
    "mult",
    [
        2013265920,
        -1,
        ["-", 1],
        [[2, "*", 2], "-", 5],
        [2013265919, "+", 1],
        [["gate", "-", "gate"], "-", 1],
        [2013265926, "-", 6],
    ],
)
def test_memory_receive_bytes_use_constant_field_value_of_multiplicity(mult):
    ref = circuit(buses=[{"id": 1, "mult": mult, "args": [1, 8, "x", "y", 12]}])
    assert byte_ranges(ref) == [("x", 0, 255), ("y", 0, 255)]


@pytest.mark.parametrize(
    "mult", [0, 1, ["-", 2], "gate", ["gate", "-", "gate"], [2013265921, "+", 0]]
)
def test_memory_send_or_unproved_receive_does_not_assert_bytes(mult):
    ref = circuit(buses=[{"id": 1, "mult": mult, "args": [1, 8, "x", "y", 12]}])
    assert byte_ranges(ref) == []


def test_one_bit_reference_lookup_implies_booleanity_of_an_affine_expression():
    expression = [[7, "*", "x"], "-", [13, "*", "y"]]
    ref = circuit(buses=[{"id": 3, "mult": 1, "args": [expression, 1]}])
    s = reference_solver(VarTable(), ref)
    proof = s.implies([expression, "*", [expression, "-", 1]])
    assert isinstance(proof, Implied)
    assert any("lookup-range:b0:boolean" in t for t in proof.premises)


def test_inactive_one_bit_lookup_gives_no_booleanity_premise():
    expression = [[7, "*", "x"], "-", [13, "*", "y"]]
    ref = circuit(buses=[{"id": 3, "mult": "gate", "args": [expression, 1]}])
    s = reference_solver(VarTable(), ref)
    assert isinstance(s.implies([expression, "*", [expression, "-", 1]]), Unknown)
