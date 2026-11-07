"""Kept source reads are certified independently of candidate transformations."""

from copy import deepcopy

from src.polysolver import VarTable
from src.redesign.adapter import reference_solver
from src.redesign.circuit import Circuit
from src.redesign.reference_reads import compile_reference_reads


def fixture(symbolic=False, clock_gap=True):
    constraints = [
        [[["t0", "-", "p0"], "-", "lo0"], "-", 1],
        [[["t1", "-", "p1"], "-", "lo1"], "-", 1],
    ]
    if clock_gap:
        constraints.append(["t1", "-", ["t0", "+", 3]])
    if symbolic:
        constraints += [["gate", "-", 1], ["space", "-", 1], ["pointer", "-", 4]]
    rows = []
    for mult, pointer, data, timestamp in (
        (-1, 4, "input", "p0"),
        (1, 4, "sent", "t0"),
        (-1, "pointer" if symbolic else 4, "received", "p1"),
        (1, 4, "output", "t1"),
    ):
        rows.append(
            {
                "id": 1,
                "mult": [mult, "*", "gate"] if symbolic else mult,
                "args": ["space" if symbolic else 1, pointer, data, 0, 0, 0, timestamp],
            }
        )
    rows += [{"id": 3, "mult": 1, "args": [name, 4]} for name in ("lo0", "lo1")]
    source = Circuit.from_machine(
        "source", {"constraints": constraints, "bus_interactions": rows}
    )
    return source, reference_solver(VarTable(), source, constants=True)


def test_checked_source_normalization_exposes_kept_reads_and_returns_original_tuples():
    source, solver = fixture(symbolic=True)
    before = deepcopy(source)
    premise_count = len(solver._premises)
    result = compile_reference_reads(solver, source)
    assert [(p.send, p.recv) for p in result.pairs] == [(1, 2)]
    assert ["sent", "-", "received"] in [expression for expression, _ in result.facts]
    assert [4, "-", "pointer"] in [expression for expression, _ in result.facts]
    assert result.normalizations and all(item.proof for item in result.normalizations)
    assert result.assumptions and result.proofs
    assert source == before
    assert (
        len(solver._premises) == premise_count
    )  # data facts are returned, never assumed


def test_checked_source_clock_alias_can_supply_the_analysis_presentation():
    source, solver = fixture(clock_gap=False)
    assert not compile_reference_reads(solver, source).pairs
    equation = ["t1", "-", ["t0", "+", 3]]
    solver.add_premise(equation, "source-ordered-execution")
    solver.add_solved("t1", ["t0", "+", 3], "checked-clock-alias")
    result = compile_reference_reads(solver, source)
    assert [(p.send, p.recv) for p in result.pairs] == [(1, 2)]
    assert any(
        "checked-clock-alias" in support for _, support in result.solved_equations
    )


def test_unproved_pointer_and_timestamp_policy_cannot_be_replaced_by_proposals():
    source, _ = fixture(symbolic=True)
    source.constraints = [e for e in source.constraints if e != ["pointer", "-", 4]]
    solver = reference_solver(VarTable(), source, constants=True)
    result = compile_reference_reads(solver, source)
    assert not result.pairs
    assert not any(item.location.endswith(":a1") for item in result.normalizations)
    source, solver = fixture()
    assert not compile_reference_reads(
        solver, source, allow_timestamp_bounds=False
    ).facts


def test_boundary_and_an_unproved_other_space_do_not_hide_valid_source_facts():
    source, solver = fixture()
    source.bus_interactions += [
        {
            "id": 1,
            "mult": 1,
            "args": [2, "unknown_pointer", 0, 0, 0, 0, "t1"],
        }
    ]
    source.columns |= frozenset({"unknown_pointer"})
    solver = reference_solver(VarTable(), source, constants=True)
    result = compile_reference_reads(solver, source)
    assert [(p.send, p.recv) for p in result.pairs] == [(1, 2)]
    assert result.issues and len(result.facts) == 7
    assert all(p.recv != 0 and p.send != 3 for p in result.pairs)


def test_known_other_space_with_unknown_role_is_independent_but_unknown_space_is_not():
    for space, expected_pairs in ((2, 1), ("unknown_space", 0)):
        source, _ = fixture()
        source.bus_interactions.append(
            {
                "id": 1,
                "mult": "unknown_gate",
                "args": [space, 4, 0, 0, 0, 0, "t1"],
            }
        )
        source.columns |= frozenset({"unknown_gate", "unknown_space"})
        solver = reference_solver(VarTable(), source, constants=True)
        result = compile_reference_reads(solver, source)
        assert len(result.pairs) == expected_pairs
        assert result.issues


def test_compact_fact_tags_resolve_to_full_checked_source_provenance():
    source, solver = fixture(symbolic=True)
    result = compile_reference_reads(solver, source)
    evidence = [p for p in result.proofs if p.kind == "checked-source-presentation"]
    assert len(evidence) == 1 and evidence[0].support
    assert all(evidence[0].statement in tag for _, tag in result.facts)
    assert any(tag.startswith("source:c") for tag in evidence[0].support)


def test_proved_active_gated_receives_gain_explicit_byte_bounds_only_when_enabled():
    for enabled in (False, True):
        source, solver = fixture(symbolic=True)
        variable = solver.table.var("received")
        assert variable not in solver._domains
        result = compile_reference_reads(solver, source, use_ranges=enabled)
        assert bool(result.range_changes) == enabled
        if enabled:
            domain = solver._domains[variable]
            assert (domain.lo, domain.hi) == (0, 255)
            assert any("MEMORY_RECV_BYTES" in tag for tag in domain.tags)
            assert any("MEMORY_RECV_BYTES" in tag for tag in result.assumptions)
        else:
            assert variable not in solver._domains
