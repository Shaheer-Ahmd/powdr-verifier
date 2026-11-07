"""Only active reference lookups contribute range facts to the algebraic solver."""

from src.polysolver import Implied, Unknown, VarTable
from src.redesign.adapter import reference_solver
from src.redesign.circuit import Circuit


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
            ["gate", "-", ["a", "-", "b"]],
            [["a", "-", "b"], "-", 1],
            [["x", "+", [256, "*", "y"]], "-", 513],
        ],
        [
            {"id": 3, "mult": "gate", "args": ["x", 8]},
            {"id": 3, "mult": 1, "args": ["y", 8]},
        ],
    )
    s = reference_solver(VarTable(), ref, hints=[("x", 1), ("gate", 1)])
    assert isinstance(s.implies(["x", "-", 1]), Implied)
    assert s.solved_accepted == 2
    assert s.solved_rejected == 0
    assert s.solved_on_retry >= 1
    assert len(s.solved_log) == 2
