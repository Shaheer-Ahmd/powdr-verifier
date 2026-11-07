"""M5 removal certificates recheck facts instead of trusting the matcher."""

from copy import deepcopy
from types import SimpleNamespace

from src.redesign.circuit import Circuit
from src.redesign.memory_interface import plan_memory


def row(mult, pointer, data, timestamp, space=1):
    return {"id": 1, "mult": mult, "args": [space, pointer, *data, timestamp]}


def fixture():
    constraints = [
        ["t1", "-", ["t0", "+", 3]],
        [[["t0", "-", "p0"], "-", "lo0"], "-", 1],
        [[["t1", "-", "p1"], "-", "lo1"], "-", 1],
    ]
    rows = [
        row(-1, 4, ["in0", "in1", "in2", "in3"], "p0"),
        row(1, 4, ["a0", "a1", "a2", "a3"], "t0"),
        row(-1, 4, ["b0", "b1", "b2", "b3"], "p1"),
        row(1, 4, ["out0", "out1", "out2", "out3"], "t1"),
    ]
    ranges = [{"id": 3, "mult": 1, "args": [name, 4]} for name in ("lo0", "lo1")]
    before = Circuit.from_machine(
        "before", {"constraints": constraints, "bus_interactions": rows + ranges}
    )
    after = Circuit.from_machine(
        "after",
        {"constraints": constraints, "bus_interactions": [rows[0], rows[3], *ranges]},
    )
    return before, after


def test_two_access_chain_compiles_only_the_forced_interior_pair():
    before, after = fixture()
    plan = plan_memory(before, after)
    assert plan.supported
    assert plan.kept_pairs == [(0, 0), (3, 1)]
    assert [(pair.send, pair.recv) for pair in plan.interior_pairs] == [(1, 2)]
    equations = plan.interior_equalities(before)
    assert len(equations) == 7
    assert (["a0", "-", "b0"], "before:memory-interior:s1:r2:a2") in equations
    assert plan.assumptions
    assert any(p.kind == "recv-upper" and p.integer_window for p in plan.proofs)
    assert any(p.kind == "timestamp-lift" and p.support for p in plan.proofs)


def test_removing_boundary_rows_is_rejected():
    before, after = fixture()
    rows = [b for b in before.bus_interactions if b["id"] == 1]
    after = Circuit.from_machine(
        "after",
        {"constraints": after.constraints, "bus_interactions": [rows[1], rows[2]]},
    )
    plan = plan_memory(before, after)
    assert not plan.supported
    assert any(issue.code == "removed-boundary" for issue in plan.issues)
    assert not plan.interior_equalities(before)


def test_unknown_or_nonnormalized_multiplicity_is_not_a_direction_guess():
    before, after = fixture()
    before.bus_interactions[1]["mult"] = 2
    plan = plan_memory(before, after)
    assert not plan.supported
    assert any(issue.code == "symbolic-multiplicity" for issue in plan.issues)


def test_field_normalized_negative_one_is_a_receive():
    before, after = fixture()
    before.bus_interactions[0]["mult"] = [2013265920, "+", ["x", "-", "x"]]
    before.columns |= frozenset({"x"})
    after.bus_interactions[0]["mult"] = ["-", 1]
    assert plan_memory(before, after).supported


def test_wrong_sign_in_timestamp_gadget_does_not_certify_an_upper_bound():
    before, after = fixture()
    before.constraints[2] = [[["t1", "-", "p1"], "+", "lo1"], "-", 1]
    plan = plan_memory(before, after)
    assert not plan.supported
    assert any(issue.code == "integer-time-proof" for issue in plan.issues)


def test_missing_limb_range_does_not_supply_the_no_wrap_window():
    before, after = fixture()
    before.bus_interactions = [
        b for b in before.bus_interactions if b.get("args") != ["lo1", 4]
    ]
    plan = plan_memory(before, after)
    assert not plan.supported


def test_timestamp_contract_is_explicitly_required_for_removal():
    before, after = fixture()
    plan = plan_memory(before, after, allow_timestamp_bounds=False)
    assert not plan.supported
    assert plan.issues[0].code == "timestamp-contract"


def test_equal_count_is_only_a_positional_proposal():
    before, _ = fixture()
    after = deepcopy(before)
    after.label = "after"
    after.bus_interactions[1], after.bus_interactions[3] = (
        after.bus_interactions[3],
        after.bus_interactions[1],
    )
    plan = plan_memory(before, after, allow_timestamp_bounds=False)
    assert plan.supported and plan.mode == "position"
    assert plan.kept_pairs == [(0, 0), (1, 1), (2, 2), (3, 3)]
    assert not plan.interior_pairs and not plan.assumptions


def test_duplicate_timestamp_proposals_are_rejected():
    before, after = fixture()
    before.bus_interactions[3]["args"][-1] = "t0"
    assert not plan_memory(before, after).supported


def test_same_timestamp_in_different_address_spaces_is_not_a_collision():
    before, after = fixture()
    extras = []
    for old in (before.bus_interactions[0], before.bus_interactions[1]):
        copied = deepcopy(old)
        copied["args"][0] = 2
        extras.append(copied)
    before.bus_interactions += extras
    after.bus_interactions += extras
    assert plan_memory(before, after).supported


def test_wrong_memory_arity_fails_closed():
    before, after = fixture()
    before.bus_interactions[1]["args"].pop(2)
    plan = plan_memory(before, after)
    assert not plan.supported and plan.issues[0].code == "memory-arity"


def test_extracted_roles_cannot_grant_timestamp_assumptions_without_checking(
    monkeypatch,
):
    import src.redesign.memory_interface as module

    before, after = fixture()
    # The generic checker proves rows1/3 are sends; a faulty extractor calls
    # them receives. No timestamp seed from that extractor may be granted.
    faulty = SimpleNamespace(kinds={i: SimpleNamespace(kind="recv") for i in range(4)})
    monkeypatch.setattr(module, "Analysis", lambda *args, **kwargs: faulty)
    plan = plan_memory(before, after)
    assert not plan.supported
    assert plan.issues[0].code == "kind-extraction-mismatch"
    assert not plan.assumptions


def test_reference_reads_certify_kept_pairs_without_an_optimizer_removal():
    before, _ = fixture()
    empty = Circuit.from_machine("empty", {"constraints": [], "bus_interactions": []})
    plan = plan_memory(before, empty, certify_all=True)
    assert plan.supported and plan.mode == "reference-read-facts"
    assert [(pair.send, pair.recv) for pair in plan.interior_pairs] == [(1, 2)]
    assert len(plan.interior_equalities(before)) == 7
    assert not plan.kept_pairs


def test_partial_reference_read_facts_survive_an_unproved_other_cell():
    before, _ = fixture()
    before.bus_interactions += [
        row(-1, 9, [0, 0, 0, 0], "unknown_previous"),
        row(1, 9, [0, 0, 0, 0], "t1"),
    ]
    before.columns |= frozenset({"unknown_previous"})
    empty = Circuit.from_machine("empty", {"constraints": [], "bus_interactions": []})
    plan = plan_memory(before, empty, certify_all=True)
    assert not plan.supported
    assert [(pair.send, pair.recv) for pair in plan.interior_pairs] == [(1, 2)]
    assert not plan.interior_equalities(before)
    assert len(plan.interior_equalities(before, partial=True)) == 7


def test_unknown_address_space_blocks_all_partial_reference_read_facts():
    before, _ = fixture()
    before.bus_interactions += [
        row(-1, 4, [0, 0, 0, 0], "unknown_previous", space="unknown_space"),
        row(1, 4, [0, 0, 0, 0], "t1", space="unknown_space"),
    ]
    before.columns |= frozenset({"unknown_previous", "unknown_space"})
    empty = Circuit.from_machine("empty", {"constraints": [], "bus_interactions": []})
    plan = plan_memory(before, empty, certify_all=True)
    assert not plan.supported
    assert any(issue.code == "symbolic-address-space" for issue in plan.issues)
    assert not plan.interior_pairs
    assert not plan.interior_equalities(before, partial=True)
