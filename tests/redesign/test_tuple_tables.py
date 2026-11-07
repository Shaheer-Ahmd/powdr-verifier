"""Tuple checks use explicit, validated environment sizes and no defaults."""

import json

import pytest

from src.polysolver import VarTable
from src.redesign.adapter import reference_solver
from src.redesign.check import check, check_step
from src.redesign.circuit import Circuit, load_step, load_tuple_table_context
from src.redesign.lookup_rows import LookupRows
from src.redesign.table_context import TupleTableContext, tuple_table_context


def descriptor(sizes=(256, 2048), bus=7):
    return {
        "bus_map": {
            "bus_ids": {str(bus): {"Other": {"TupleRangeChecker": list(sizes)}}}
        }
    }


def reference(bits=8):
    return Circuit.from_machine(
        "ref", {"bus_interactions": [{"id": 3, "mult": 1, "args": ["x", bits]}]}
    )


def tuple_lookup(*args, bus=7):
    return {"id": bus, "mult": 1, "args": list(args)}


def test_tuple_proof_has_no_default_and_records_exact_configuration():
    ref = reference()
    s = reference_solver(VarTable(), ref)
    assert LookupRows(s, ref).prove(tuple_lookup("x", 0)) is None
    proof = LookupRows(s, ref, {7: (256, 2048)}).prove(tuple_lookup("x", 0))
    assert proof is not None and proof.rung == "configured-tuple"
    assert "configured tuple table 7 sizes [256, 2048]" in proof.support


def test_smaller_explicit_dimensions_are_checked_without_reusing_defaults():
    ref = reference()
    s = reference_solver(VarTable(), ref)
    rows = LookupRows(s, ref, {7: (16, 32)})
    assert rows.prove(tuple_lookup("x", 0)) is None
    assert rows.prove(tuple_lookup(15, 31)) is not None
    assert rows.prove(tuple_lookup(16, 0)) is None
    assert rows.prove(tuple_lookup(0, 32)) is None
    assert rows.prove(tuple_lookup(0)) is None


@pytest.mark.parametrize(
    "sizes",
    [
        (0, 2048),
        (-1, 2048),
        (1, 2048),
        (True, 2048),
        (256, "2048"),
        (3, 16),
        (256,),
        (256, 2048, 2),
        (1 << 31, 4),
    ],
)
def test_bad_sizes_are_reported_and_never_create_a_configured_tuple_proof(sizes):
    data = descriptor(sizes)
    context = tuple_table_context(data)
    assert context.errors and not context.tables
    ref = reference()
    s = reference_solver(VarTable(), ref)
    assert LookupRows(s, ref, {7: sizes}).prove(tuple_lookup(0, 0)) is None


def test_configuration_is_inherited_only_when_bus_map_is_absent():
    base = tuple_table_context(descriptor())
    assert tuple_table_context({}, base) == base
    changed = tuple_table_context(descriptor((16, 32)), base)
    assert changed.tables == {7: (16, 32)} and changed != base
    empty = tuple_table_context({"bus_map": {"bus_ids": {}}}, base)
    assert empty.tables == {} and empty.errors == () and empty != base
    malformed = tuple_table_context({"bus_map": None}, base)
    assert malformed.errors and malformed.tables == {} and malformed != base


@pytest.mark.parametrize("bad_map", [None, [], {}, {"bus_ids": None}, {"bus_ids": []}])
def test_malformed_current_bus_map_never_falls_back_to_a_valid_base(bad_map):
    base = tuple_table_context(descriptor())
    context = tuple_table_context({"bus_map": bad_map}, base)
    assert context.errors and not context.tables


def test_reserved_bus_ids_cannot_override_existing_fixed_bus_semantics():
    context = tuple_table_context(descriptor(bus=3))
    assert context.errors and not context.tables


def test_from_dump_preserves_explicit_current_configuration_and_errors():
    base = tuple_table_context(descriptor())
    raw = {"constraints": [], "bus_interactions": [tuple_lookup(0, 0)]}
    inherited = Circuit.from_dump("before", raw, base)
    changed = Circuit.from_dump("after", {**raw, **descriptor((16, 32))}, base)
    assert inherited.tuple_tables == {7: (256, 2048)}
    assert changed.tuple_tables == {7: (16, 32)}
    assert inherited.tuple_tables != changed.tuple_tables
    malformed = Circuit.from_dump("bad", {**raw, **descriptor((0, 32))}, base)
    assert malformed.tuple_table_errors and not malformed.tuple_tables


def test_explicit_dynamic_tuple_bus_stays_an_obligation():
    raw = {
        "constraints": [],
        "bus_interactions": [tuple_lookup(0, 0, bus=9)],
        **descriptor(bus=9),
    }
    circuit = Circuit.from_dump("dynamic", raw)
    assert circuit.stateless == [tuple_lookup(0, 0, bus=9)]


def test_load_step_uses_base_context_but_preserves_a_changed_step(tmp_path):
    group = tmp_path / "guest-test"
    group.mkdir()
    machine = {"constraints": [], "bus_interactions": [tuple_lookup(0, 0)]}
    (group / "apc_candidate_0_000_unopt.json").write_text(
        json.dumps({"machine": machine, **descriptor()})
    )
    (group / "apc_candidate_0_001_solver.json").write_text(json.dumps(machine))
    (group / "apc_candidate_0_002_range_constraints.json").write_text(
        json.dumps({**machine, **descriptor((16, 32))})
    )
    assert load_tuple_table_context("test", "0", tmp_path) == TupleTableContext(
        {7: (256, 2048)}
    )
    before = load_step("test", "0", "001", tmp_path)
    after = load_step("test", "0", "002", tmp_path)
    assert before.tuple_tables == {7: (256, 2048)}
    assert after.tuple_tables == {7: (16, 32)}


@pytest.mark.parametrize(
    "current",
    [
        descriptor((16, 32)),
        descriptor((0, 32)),
        {"bus_map": None},
        {"bus_map": {"bus_ids": {}}},
    ],
)
def test_changed_environment_cannot_bypass_checks_through_identical_bus_syntax(current):
    raw = {"constraints": [], "bus_interactions": [tuple_lookup(0, 0)]}
    before = Circuit.from_dump("before", {**raw, **descriptor()})
    after = Circuit.from_dump("after", {**raw, **current})
    reports = check_step(before, after, {}, include_stateful=True)
    assert all(not r.verified for r in reports)
    assert all(
        any(
            o.rung == "undecided" and o.reason == "lookup environment differs"
            for o in r.obligations
        )
        for r in reports
    )


def test_identically_malformed_environments_still_fail():
    raw = {
        "constraints": [],
        "bus_interactions": [tuple_lookup(0, 0)],
        **descriptor((0, 2048)),
    }
    before = Circuit.from_dump("before", raw)
    after = Circuit.from_dump("after", raw)
    assert all(
        not r.verified for r in check_step(before, after, {}, include_stateful=True)
    )


def test_real_range_constraints_pass_is_fully_discharged_with_declared_tuple_sizes():
    reports = check("keccak", "2104552", "037", "038", include_stateful=True)
    assert all(r.verified for r in reports)
    assert any(o.rung == "configured-tuple" for r in reports for o in r.obligations)
    assert all(any(o.rung == "environment" for o in r.obligations) for r in reports)
