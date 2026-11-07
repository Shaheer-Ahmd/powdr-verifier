"""M5 witness polarity and model boundary tests, with no SMT backend."""

from src.redesign.check import check, check_step
from src.redesign.circuit import Circuit


def circuit(label, constraints=(), buses=(), derived=()):
    return Circuit.from_machine(
        label,
        {
            "constraints": list(constraints),
            "bus_interactions": list(buses),
            "derived_columns": list(derived),
        },
    )


def bridge(mult, pc, timestamp):
    return {"id": 0, "mult": mult, "args": [pc, timestamp]}


def read(value, pointer=8, mult=-1):
    return {
        "id": 1,
        "mult": mult % 2013265921,
        "args": [1, pointer, value, 0, 0, 0, "previous"],
    }


def two_instructions():
    before = circuit(
        "before",
        buses=[
            bridge(-1, 10, "t0"),
            bridge(1, 14, ["t0", "+", 1]),
            bridge(-1, 14, "t1"),
            bridge(1, 18, ["t1", "+", 1]),
        ],
    )
    after = circuit(
        "after",
        [["t1", "-", ["t0", "+", 1]]],
        [bridge(-1, 10, "t0"), bridge(1, 18, ["t1", "+", 1])],
    )
    return before, after


def test_ordered_contract_proves_optimization_and_preserves_endpoints():
    before, after = two_instructions()
    assert not all(
        r.verified for r in check_step(before, after, {}, include_stateful=True)
    )
    reports = check_step(before, after, {}, interface_model=True)
    assert all(r.verified for r in reports)
    assert all(r.interface_model for r in reports)
    assert "legacy-ordered-execution-v1" in reports[0].model_assumptions


def test_wrong_exit_pc_cannot_be_hidden_by_reference_contract():
    before, after = two_instructions()
    after.bus_interactions[-1]["args"][0] = 19
    reports = check_step(before, after, {}, interface_model=True)
    assert all(not r.verified for r in reports)
    assert any(
        o.reason == "interface: field equality" for r in reports for o in r.obligations
    )


def test_candidate_double_multiplicity_is_not_a_legal_execution_row():
    before = circuit("before", buses=[bridge(-1, 10, "t"), bridge(1, 18, "t")])
    after = circuit(
        "after",
        buses=[
            bridge(-1, 10, "t"),
            bridge(1, 14, "t"),
            bridge(-2, 14, "t"),
            bridge(2, 14, "t"),
            bridge(-1, 14, "t"),
            bridge(1, 18, "t"),
        ],
    )
    reports = check_step(before, after, {}, interface_model=True)
    assert all(not r.verified for r in reports)


def test_fresh_read_columns_are_witnesses_not_reference_assumptions():
    before = circuit("before", buses=[read("x")])
    after = circuit("after", [["y", "-", "y"]], [read("y")])
    reports = check_step(before, after, {}, interface_model=True)
    assert all(r.verified for r in reports)
    assert reports[0].mapping.defs["y"] == "x"
    assert reports[1].mapping.defs["x"] == "y"


def test_receive_address_is_computed_and_must_be_proved():
    before = circuit("before", buses=[read("x", 8)])
    after = circuit("after", buses=[read("x", 12)])
    assert all(
        not r.verified for r in check_step(before, after, {}, interface_model=True)
    )


def test_recorded_read_definition_is_not_overridden_by_a_free_witness():
    before = circuit("before", buses=[read("x")])
    after = circuit("after", buses=[read("y")], derived=[[False, "y", {"Constant": 5}]])
    reports = check_step(before, after, {}, interface_model=True)
    assert not reports[0].verified
    assert reports[0].mapping.defs["y"] == 5


def test_inactive_fields_need_no_witness_or_equality():
    before = circuit("before", buses=[read("unused_before", 8, 0)])
    after = circuit("after", buses=[read("unused_after", 12, 0)])
    assert all(r.verified for r in check_step(before, after, {}, interface_model=True))


def test_boundary_memory_read_cannot_be_removed_as_an_interior_pair():
    before, after = circuit("before", buses=[read("x")]), circuit("after")
    reports = check_step(before, after, {}, interface_model=True)
    assert all(not r.verified for r in reports)
    assert all(
        any(o.reason == "interface: unsupported" for o in r.obligations)
        for r in reports
    )


def test_documented_real_memory_and_execution_acceptance_examples():
    for block, start, end in (("2099512", "010", "011"), ("2099544", "000", "001")):
        assert all(
            r.verified for r in check("keccak", block, start, end, interface_model=True)
        )


def test_unknown_stateful_bus_cannot_be_silently_removed():
    before = circuit("before", buses=[{"id": 999, "mult": 1, "args": [8]}])
    after = circuit("after")
    assert all(
        not r.verified for r in check_step(before, after, {}, interface_model=True)
    )


def test_fresh_execution_entry_values_are_pinned_as_read_witnesses():
    before = circuit(
        "before",
        buses=[bridge(-1, "pc", "t"), bridge(1, ["pc", "+", 4], ["t", "+", 1])],
    )
    after = circuit(
        "after",
        buses=[
            bridge(-1, "new_pc", "new_t"),
            bridge(1, ["new_pc", "+", 4], ["new_t", "+", 1]),
        ],
    )
    reports = check_step(before, after, {}, interface_model=True)
    assert all(r.verified for r in reports)
    assert reports[0].mapping.defs == {"new_pc": "pc", "new_t": "t"}
    assert reports[1].mapping.defs == {"pc": "new_pc", "t": "new_t"}


def test_rv32_zero_register_is_an_explicit_reference_contract():
    before = circuit("before", buses=[read("x", pointer=0)])
    after = circuit("after", buses=[read(0, pointer=0)])
    generic = check_step(before, after, {}, interface_model=True)
    assert not generic[0].verified
    rv32 = check_step(before, after, {}, rv32_zero_register=True)
    assert all(r.verified for r in rv32)
    assert all(
        any("RV32 zero-register" in a for a in r.model_assumptions) for r in rv32
    )


def test_zero_register_profile_does_not_assume_candidate_reads_are_zero():
    before = circuit("before", buses=[read(1, pointer=0)])
    after = circuit("after", buses=[read("x", pointer=0)])
    # Soundness reference is After. The profile requires its x=0, so it
    # cannot justify reconstructing a candidate constant-one read.
    report = check_step(before, after, {}, ["soundness"], rv32_zero_register=True)[0]
    assert not report.verified
