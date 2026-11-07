"""A nonzero interval permits field cancellation, including wrapped lifts."""

from itertools import product

from src.polysolver import Implied, PolySolver, Unknown, VarTable, poly
from src.polysolver.nonzero_factor import cancel_nonzero_factors


def make(p=101):
    return PolySolver(VarTable(), ["a", "x", "y"], p=p, max_terms=p - 1)


def test_nonzero_factor_implies_its_remaining_factor_and_exact_multiples():
    solver = make()
    solver.add_premise(["a", "*", "x"], "product-zero")
    solver.add_range("x", 2, 20, "nonzero-range")
    target = [[2, "*", "a"], "*", ["x", "-", 1]]
    proof = solver.implies(target)
    assert isinstance(proof, Implied) and proof.rule == "nonzero-factor"
    assert {"product-zero", "nonzero-range"} <= set(proof.premises)


def test_range_including_zero_and_unrelated_targets_have_countermodels():
    solver = make()
    solver.add_premise(["a", "*", "x"], "product-zero")
    solver.add_range("x", 0, 20, "possibly-zero")
    assert isinstance(solver.implies("a"), Unknown)
    solver.add_range("x", 2, 20, "nonzero")
    assert isinstance(solver.implies("y"), Unknown)


def test_factor_expression_crossing_a_multiple_of_p_is_not_nonzero():
    solver = make(7)
    solver.add_premise(["a", "*", ["x", "+", 1]], "product-zero")
    solver.add_range("x", 5, 6, "wrapping")
    assert isinstance(solver.implies("a"), Unknown)
    # a=1,x=6 satisfies the source and violates the proposed a=0 conclusion.
    assert 1 * (6 + 1) % 7 == 0


def test_inverse_radix_factor_normalization_retains_small_integer_intervals():
    solver = make()
    coefficient = pow(4, -1, solver.p)
    difference = ["a", "-", "x"]
    factor = [coefficient, "*", difference]
    solver.add_premise([factor, "*", [factor, "-", 1]], "boolean-carry")
    solver.add_range("a", 0, 3, "a-range")
    solver.add_range("x", 0, 3, "x-range")
    proof = solver.implies(difference)
    assert isinstance(proof, Implied) and proof.rule == "nonzero-factor"


def test_multiple_cancelled_factors_and_caps():
    solver = make()
    solver.add_premise([["a", "*", "x"], "*", "y"], "product-zero")
    solver.add_range("x", 2, 20, "x-range")
    solver.add_range("y", 90, 100, "y-range")
    proof = solver.implies("a")
    assert isinstance(proof, Implied) and proof.rule == "nonzero-factor"
    key = poly.zkey(poly.expand("a", solver._plain, solver.p), solver.p)
    assert cancel_nonzero_factors(solver, key, max_premises=0) is None
    assert cancel_nonzero_factors(solver, key, max_factors=1) is None


def test_every_small_field_reference_model_satisfies_each_cancellation_proof():
    for p in (5, 7, 11):
        for lo in range(p):
            for hi in range(lo, p):
                solver = make(p)
                solver.add_premise(["a", "*", ["x", "+", 1]], "product-zero")
                solver.add_range("x", lo, hi, "interval")
                proof = solver.implies("a")
                models = [
                    (a, x)
                    for a, x in product(range(p), range(lo, hi + 1))
                    if a * (x + 1) % p == 0
                ]
                if isinstance(proof, Implied):
                    assert models and all(a == 0 for a, _ in models)
                if hi == p - 1:
                    assert isinstance(proof, Unknown)
