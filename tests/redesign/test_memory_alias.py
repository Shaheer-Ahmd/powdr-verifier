"""Finite alias covers and edge forcing checked against independent oracles."""

import itertools
import random
from types import SimpleNamespace

from src.membus.facts import Src
from src.polysolver import VarTable
from src.polysolver.bounds import BoundPolySolver
from src.redesign.memory_alias import (
    AddressDescriptor,
    alias_partitions,
    perfect_cell_matching,
    pointer_descriptor,
    symbolic_space_plan,
)


def descriptor(base, offset):
    return AddressDescriptor(((base, 1),), offset, 16, ())


def partition(values):
    groups = {}
    for i, value in enumerate(values):
        groups.setdefault(value, []).append(i)
    return tuple(
        sorted((tuple(group) for group in groups.values()), key=lambda group: group[0])
    )


def test_two_base_cover_contains_every_actual_alias_partition():
    descriptors = [
        descriptor("a", 0),
        descriptor("a", 4),
        descriptor("b", 0),
        descriptor("b", 4),
    ]
    worlds, modulus = alias_partitions(descriptors)
    assert modulus == 16
    assert len(worlds) == 6
    for a, b in itertools.product(range(32), repeat=2):
        assert partition((a, a + 4, b, b + 4)) in worlds


def test_low_bit_collision_is_not_assumed_to_be_full_pointer_equality():
    worlds, _ = alias_partitions([descriptor("a", 0), descriptor("b", 0)])
    assert ((0,), (1,)) in worlds
    assert ((0, 1),) in worlds


def test_unsupported_high_bit_group_or_many_bases_declines():
    assert alias_partitions([descriptor("a", 0), descriptor("a", 0)]) is None
    assert (
        alias_partitions([descriptor("a", 0), descriptor("b", 0), descriptor("c", 0)])
        is None
    )


def test_alias_cover_budget_does_not_return_a_truncated_proof():
    assert (
        alias_partitions([descriptor("a", 0), descriptor("b", 0)], max_worlds=1) is None
    )


def brute_matchings(sends, recvs):
    rights = [-1, *(ordinal for _, ordinal in sends)]
    out = []
    time = {ordinal: t for t, ordinal in sends}
    for assigned in itertools.permutations(rights):
        if assigned[-1] == -1:
            continue
        if all(
            right == -1 or time[right] <= threshold
            for (threshold, _), right in zip(recvs, assigned[:-1], strict=True)
        ):
            out.append(
                dict(
                    zip([*(ordinal for _, ordinal in recvs), -1], assigned, strict=True)
                )
            )
    return out


def test_matching_and_edge_deletion_agree_with_exhaustive_matchings():
    rng = random.Random(9126)
    for _ in range(220):
        n = rng.randint(1, 4)
        sends = [(i * 3, 100 + i) for i in range(n)]
        recvs = [(rng.randint(-1, n * 3), 10 + i) for i in range(n)]
        models = brute_matchings(sends, recvs)
        match = perfect_cell_matching(sends, recvs)
        assert (match is not None) == bool(models)
        if match is not None:
            assert match in models
        for _, recv in recvs:
            for _, send in sends:
                alternate = perfect_cell_matching(sends, recvs, forbidden=(recv, send))
                expected = [m for m in models if m[recv] != send]
                assert (alternate is not None) == bool(expected)
                if alternate is not None:
                    assert alternate in expected


def pointer_fixture(delta=1, high=7, bounded_base=True):
    # Over F257,16^-1=-16. The two factors admit k=0 or k=-16,
    # so a 16-residue low-address fact is justified without choosing a root.
    k = [["low", "-", "base"], "-", 4]
    factor = [16, "*", k]
    constraint = [factor, "*", [factor, "-", delta]]
    solver = BoundPolySolver(VarTable(), ["low", "base", "high"], p=257, max_terms=128)
    solver.add_premise(constraint, "gadget")
    solver.add_range("low", 0, 15, "low-range")
    solver.add_range("high", 0, high, "high-range")
    if bounded_base:
        solver.add_range("base", 0, 15, "base-range")
    proposal = SimpleNamespace(
        weights=(("base", 1),), offset=4, sources=(Src("constraint", 0),)
    )
    analysis = SimpleNamespace(
        machine={"constraints": [constraint]},
        affine=lambda col: proposal if col == "low" else None,
    )
    return solver, analysis, ["low", "+", [16, "*", "high"]]


def test_pointer_certificate_keeps_both_feasible_roots():
    solver, analysis, pointer = pointer_fixture()
    proof = pointer_descriptor(solver, analysis, pointer, "ref")
    assert proof is not None
    assert proof.modulus == 16 and proof.offset == 4 and proof.base == (("base", 1),)
    assert "ref:c0" in proof.support


def test_pointer_gadget_with_admitted_nonmultiple_root_is_rejected():
    solver, analysis, pointer = pointer_fixture(delta=16)
    assert pointer_descriptor(solver, analysis, pointer) is None


def test_proposed_pointer_source_must_follow_from_reference_premises():
    _, analysis, pointer = pointer_fixture()
    solver = BoundPolySolver(VarTable(), ["low", "base", "high"], p=257, max_terms=128)
    for name, hi in (("low", 15), ("base", 15), ("high", 7)):
        solver.add_range(name, 0, hi, name + "-range")
    assert pointer_descriptor(solver, analysis, pointer) is None


def test_pointer_integer_wrap_or_missing_base_range_is_rejected():
    solver, analysis, pointer = pointer_fixture(high=31)
    assert pointer_descriptor(solver, analysis, pointer) is None
    solver, analysis, pointer = pointer_fixture(bounded_base=False)
    assert pointer_descriptor(solver, analysis, pointer) is None


def test_self_referential_proposed_base_is_not_trusted():
    solver, analysis, pointer = pointer_fixture()
    bad = SimpleNamespace(
        weights=(("low", -1),), offset=4, sources=(Src("constraint", 0),)
    )
    analysis.affine = lambda col: bad if col == "low" else None
    assert pointer_descriptor(solver, analysis, pointer) is None


def alias_forcing_fixture(monkeypatch, b_before, certify_all=False):
    import src.redesign.memory_alias as module

    def proposed(solver, analysis, pointer, label):
        return descriptor(pointer, 0)

    monkeypatch.setattr(module, "pointer_descriptor", proposed)
    solver = BoundPolySolver(
        VarTable(), ["pa", "pb", "a0", "a1", "bt", "p0", "p1", "bp"]
    )
    for name in ("a0", "a1", "bt", "p0", "p1", "bp"):
        solver.add_range(name, 0, 100, "fixture-clock")
    pointers = ("pa", "pa", "pa", "pa", "pb", "pb")
    clocks = ("p0", "a0", "p1", "a1", "bp", "bt")
    kinds = [solver.p - 1, 1, solver.p - 1, 1, solver.p - 1, 1]
    rows = [
        {"id": 1, "mult": kind, "args": [2, pointer, 0, 0, 0, 0, clock]}
        for pointer, clock, kind in zip(pointers, clocks, kinds, strict=True)
    ]
    times = {
        "a0": 4 if b_before else 0,
        "a1": 8 if b_before else 4,
        "bt": 0 if b_before else 2,
    }
    uppers = {
        "p0": 3 if b_before else -1,
        "p1": 7 if b_before else 3,
        "bp": -1 if b_before else 1,
    }
    return symbolic_space_plan(
        solver,
        None,
        rows,
        kinds,
        list(range(6)),
        {1, 2},
        times,
        dict.fromkeys(times, 0),
        0,
        uppers,
        2,
        "fixture",
        certify_all=certify_all,
    )


def test_indirect_alias_can_destroy_an_individually_unique_cell_pair(monkeypatch):
    pairs, proofs, issues = alias_forcing_fixture(monkeypatch, b_before=False)
    assert not pairs and not proofs
    assert issues[0].code == "symbolic-unforced-pair"


def test_indirect_alias_before_local_pair_preserves_the_forced_edge(monkeypatch):
    pairs, proofs, issues = alias_forcing_fixture(monkeypatch, b_before=True)
    assert not issues
    assert [(pair.send, pair.recv) for pair in pairs] == [(1, 2)]
    assert proofs and "2 partitions" in proofs[0].statement


def test_reference_alias_mode_keeps_only_universally_forced_interior_edges(monkeypatch):
    pairs, proofs, issues = alias_forcing_fixture(
        monkeypatch, b_before=False, certify_all=True
    )
    assert not pairs and proofs and not issues
    pairs, proofs, issues = alias_forcing_fixture(
        monkeypatch, b_before=True, certify_all=True
    )
    assert not issues and [(pair.send, pair.recv) for pair in pairs] == [(1, 2)]


def test_real_indirect_alias_case_forces_every_removed_pair_without_smt():
    from src.redesign.circuit import load_step
    from src.redesign.memory_interface import plan_memory

    before = load_step("keccak", "2100224", "021")
    after = load_step("keccak", "2100224", "022")
    plan = plan_memory(before, after)
    assert plan.supported, plan.issues
    assert len(plan.interior_pairs) == 141
    assert all(pair.address_space == 2 for pair in plan.interior_pairs)
    proofs = [proof for proof in plan.proofs if proof.kind == "alias-open-forcing"]
    assert len(proofs) == 1 and "156 partitions" in proofs[0].statement
    assert proofs[0].support
