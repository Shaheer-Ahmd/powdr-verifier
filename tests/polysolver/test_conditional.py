"""Conditional range branches are checked against independent finite-field models."""

from itertools import product

import pytest

from src.polysolver import (
    Implied,
    PolySolver,
    UndefinedVariable,
    Unknown,
    VarTable,
    poly,
)
from src.polysolver.conditional import conditional_range_proof
from src.polysolver.quotient import _fork


def make(p=101):
    solver = PolySolver(VarTable(), ["a", "x", "y", "z"], p=p, max_terms=p - 1)
    solver.add_premise(["a", "*", ["a", "-", 1]], "bit")
    solver.add_range("x", 0, 1, "x-range")
    solver.add_premise(["a", "*", ["x", "+", "y"]], "relation")
    return solver


def test_range_activates_only_in_its_branch_and_narrows_symbolic_data():
    solver = make()
    before = dict(solver._domains)
    solver.add_conditional_range("y", "a", 0, 1, "conditional-y")
    assert solver._domains == before
    proof = solver.implies(["a", "*", "x"])
    assert isinstance(proof, Implied) and proof.rule == "conditional-range-cases"
    assert {"bit", "relation", "x-range", "conditional-y"} <= set(proof.premises)
    assert isinstance(solver.implies("x"), Unknown)
    assert solver._domains == before


def test_interval_contradiction_excludes_a_branch_with_a_nonzero_gate():
    solver = make()
    solver.add_conditional_range(["y", "-", 1], [2, "*", "a"], 0, 1, "positive-y")
    proof = solver.implies("a")
    assert isinstance(proof, Implied) and proof.rule == "conditional-range-cases"
    assert "positive-y" in proof.premises


def test_missing_zero_and_unknown_gates_do_not_add_unconditional_ranges():
    for gate in (0, "z"):
        solver = make()
        solver.add_conditional_range("y", gate, 0, 1, "conditional-y")
        assert isinstance(solver.implies(["a", "*", "x"]), Unknown)
    assert isinstance(make().implies(["a", "*", "x"]), Unknown)


def test_all_detectably_inconsistent_branches_are_deliberately_unused():
    solver = make()
    solver.add_premise([["a", "*", "y"], "+", 1], "first-impossible")
    solver.add_premise([[[1, "-", "a"], "*", "y"], "+", 1], "second-impossible")
    solver.add_conditional_range("y", "a", 0, 1, "conditional-y")
    assert isinstance(solver.implies(["a", "*", "z"]), Unknown)


def test_caps_and_undeclared_expressions_cannot_supply_a_proof():
    solver = make()
    with pytest.raises(UndefinedVariable):
        solver.add_conditional_range("private-candidate", "a", 0, 1, "bad")
    with pytest.raises(UndefinedVariable):
        solver.add_conditional_range("y", "private-candidate", 0, 1, "bad")
    with pytest.raises(ValueError):
        solver.add_conditional_range("y", "a", -1, 1, "bad")
    solver.add_conditional_range("y", "a", 0, 1, "conditional-y")
    key = poly.zkey(poly.expand(["a", "*", "x"], solver._plain, solver.p), solver.p)
    for cap in ("max_rows", "max_conditions", "max_branches"):
        assert conditional_range_proof(solver, key, **{cap: 0}) is None
    assert conditional_range_proof(solver, key, max_branches=1) is None


def test_quotient_fork_preserves_conditions_without_sharing_mutable_store():
    solver = make()
    solver.add_conditional_range("y", "a", 0, 1, "conditional-y")
    fork = _fork(solver)
    assert fork._conditional_ranges == solver._conditional_ranges
    assert fork._conditional_ranges is not solver._conditional_ranges
    assert isinstance(fork.implies(["a", "*", "x"]), Implied)
    fork.add_conditional_range("z", 1, 0, 0, "private")
    assert len(solver._conditional_ranges) == 1


def test_independent_exhaustive_prime_field_oracle_includes_wrapping_controls():
    for p in (5, 7, 11):
        for lower, upper in ((0, 1), (1, 2), (0, p - 1)):
            solver = make(p)
            solver.add_conditional_range("y", "a", lower, upper, "conditional-y")
            query = ["a", "*", "x"]
            proof = solver.implies(query)
            models = []
            for a, x, y in product(range(p), repeat=3):
                if a * (a - 1) % p or x > 1 or a * (x + y) % p:
                    continue
                if a and not lower <= y <= upper:
                    continue
                models.append((a, x, y))
            if isinstance(proof, Implied):
                assert models and all(a * x % p == 0 for a, x, _ in models)
            if upper == p - 1:
                assert any(a * x % p != 0 for a, x, _ in models)
                assert isinstance(proof, Unknown)
