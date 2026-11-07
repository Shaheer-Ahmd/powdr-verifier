"""Piecewise witnesses rename only candidate variables and cover every byte."""

from copy import deepcopy

from src.polysolver import Implied, VarTable, poly
from src.polysolver.bounds import BoundPolySolver
from src.redesign.circuit import Circuit
from src.redesign.witness_view import plan_shared_recipe_witness


def fixture(recipe=None, hi=3):
    recipe = recipe or {"IfEqZero": ["b", {"Constant": 0}, {"Constant": 1}]}
    before = Circuit.from_machine(
        "before",
        {
            "constraints": [["m", "*", ["m", "-", 1]]],
            "bus_interactions": [{"id": 6, "mult": "m", "args": ["b", 0, 0, 0]}],
        },
    )
    after = Circuit.from_machine(
        "after",
        {
            "constraints": [["m", "*", ["m", "-", 1]]],
            "bus_interactions": [{"id": 6, "mult": "m", "args": ["b", 0, 0, 0]}],
            "derived_columns": [[False, "m", recipe]],
        },
    )
    solver = BoundPolySolver(VarTable(), after.columns)
    solver.add_premise(after.constraints[0], "actual-marker-booleanity")
    solver.add_range("b", 0, hi, "reference-byte-range")
    solver.propagate()
    return before, after, solver


def value(expr, env):
    return poly.expand(expr, lambda n: poly.const(env[n], 2013265921), 2013265921).get(
        (), 0
    )


def test_shared_name_is_renamed_only_on_the_candidate_side():
    before, after, solver = fixture()
    old_before, old_after = deepcopy(before), deepcopy(after)
    plan = plan_shared_recipe_witness(after, before, solver)
    assert plan.supported and len(plan.leaves) == 2
    fresh = plan.renames["m"]
    assert (
        fresh in plan.renamed_candidate.columns
        and "m" not in plan.renamed_candidate.columns
    )
    assert plan.renamed_candidate.constraints[0][0] == fresh
    assert plan.renamed_candidate.bus_interactions[0]["mult"] == fresh
    assert before == old_before and after == old_after
    # Neither the recipe nor any branch range is a reference premise.
    assert not isinstance(solver.implies("m"), Implied)
    assert (solver.interval("b").lo, solver.interval("b").hi) == (0, 3)


def test_byte_partition_is_disjoint_exhaustive_and_defs_are_flat():
    before, after, solver = fixture()
    plan = plan_shared_recipe_witness(after, before, solver)
    for b in range(4):
        fitting = [
            leaf
            for leaf in plan.leaves
            if all(lo <= b <= hi for n, lo, hi in leaf.reference_ranges if n == "b")
        ]
        assert len(fitting) == 1
        leaf = fitting[0]
        solver.make_defs(leaf.flat_defs)
        assert value(leaf.flat_defs[plan.renames["m"]], {"b": b}) == int(b != 0)
    (proof,) = plan.coverage_proofs
    assert (proof.lo, proof.hi, proof.root) == (0, 3, 0)
    assert [part[1:] for part in proof.children] == [(0, 0), (1, 3)]
    assert "reference-byte-range" in proof.source


def test_nested_zero_and_internal_root_tests_make_three_leaves():
    recipe = {
        "IfEqZero": [
            "b",
            {"Constant": 7},
            {
                "IfEqZero": [
                    ["b", "-", 1],
                    {"Constant": 9},
                    {"QuotientOrZero": [["b", "-", 1], 1]},
                ]
            },
        ]
    }
    before, after, solver = fixture(recipe)
    plan = plan_shared_recipe_witness(after, before, solver)
    assert plan.supported and len(plan.leaves) == 3
    for b in range(4):
        (leaf,) = [
            leaf
            for leaf in plan.leaves
            if all(lo <= b <= hi for _, lo, hi in leaf.reference_ranges)
        ]
        expected = 7 if b == 0 else 9 if b == 1 else b - 1
        assert value(leaf.flat_defs[plan.renames["m"]], {"b": b}) == expected


def test_unbounded_or_nonbyte_condition_fails_closed():
    before, after, solver = fixture(hi=256)
    plan = plan_shared_recipe_witness(after, before, solver)
    assert not plan.supported and not plan.leaves
    assert "certified byte" in plan.issues[0]


def test_budget_never_returns_a_partial_cover():
    before, after, solver = fixture()
    plan = plan_shared_recipe_witness(after, before, solver, max_leaves=1)
    assert not plan.supported and not plan.leaves and "budget" in plan.issues[0]


def test_existing_candidate_recipe_is_not_replaced_by_a_reference_recipe():
    before, after, solver = fixture()
    before.derived["m"] = [{"Constant": 0}]
    plan = plan_shared_recipe_witness(after, before, solver)
    assert not plan.supported and not plan.renames


def test_nonconstant_quotient_terminal_is_an_explicit_unsupported_case():
    recipe = {"IfEqZero": ["b", {"Constant": 0}, {"QuotientOrZero": [1, "m"]}]}
    before, after, solver = fixture(recipe)
    plan = plan_shared_recipe_witness(after, before, solver)
    assert not plan.supported and not plan.leaves
    assert "typed quotient leaves" in plan.issues[0]


def test_a_proposed_recipe_does_not_prove_candidate_constraints():
    before, after, solver = fixture()
    before.constraints.append(["m", "*", "b"])
    plan = plan_shared_recipe_witness(after, before, solver)
    (positive,) = [
        leaf for leaf in plan.leaves if leaf.reference_ranges == (("b", 1, 3),)
    ]
    fresh = plan.renames["m"]
    # On b!=0 this proposed m=1 witness would violate m*b=0. The caller
    # must discover this by replay; compiling a recipe alone proves nothing.
    assert not isinstance(
        solver.implies([fresh, "*", "b"], solver.make_defs(positive.flat_defs)), Implied
    )


def test_join_rejects_a_truncated_or_overlapping_partition():
    from dataclasses import replace

    from src.redesign.witness_view import check_witness_cover

    before, after, solver = fixture()
    plan = plan_shared_recipe_witness(after, before, solver)
    assert check_witness_cover(plan)
    missing = deepcopy(plan)
    missing.leaves.pop()
    assert not check_witness_cover(missing)
    overlapping = deepcopy(plan)
    split = overlapping.coverage_proofs[0]
    overlapping.coverage_proofs[0] = replace(
        split, children=((split.children[0][0], 0, 0), (split.children[1][0], 0, 3))
    )
    assert not check_witness_cover(overlapping)
