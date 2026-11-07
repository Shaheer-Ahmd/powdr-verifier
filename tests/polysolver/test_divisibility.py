"""Single-premise polynomial multiples have an exact, solver-free certificate."""

from itertools import product
import random

from src.polysolver import Implied, PolySolver, Unknown, VarTable, poly as P
from src.polysolver.divisibility import Limits, exact_quotient


def _expand(e, p=17):
    return P.expand(e, lambda n: P.var_poly(int(n)), p)


def _evaluate(polynomial, assignment, p):
    return (
        sum(
            c * _product(pow(assignment[v], exponent, p) for v, exponent in m)
            for m, c in polynomial.items()
        )
        % p
    )


def _product(values):
    result = 1
    for value in values:
        result *= value
    return result


def test_multivariate_nonlinear_product_and_field_scalar():
    divisor = _expand([["0", "*", "0"], "+", "1"])
    quotient = _expand([["0", "*", "1"], "+", 3])
    target = P.mul(divisor, quotient, 17)
    assert exact_quotient(target, divisor, 17) == quotient
    scaled = P.scale(divisor, 5, 17)
    answer = exact_quotient(target, scaled, 17)
    assert answer is not None and P.mul(answer, scaled, 17) == target


def test_dense_monomial_order_handles_sparse_tuple_order_reversal():
    # Sparse tuple order ranks x before y, but x*y before x^2. A division
    # order must preserve the first comparison under multiplication by x.
    divisor = _expand(["0", "+", "1"])
    target = _expand([[["0", "+", "1"], "*", "0"], "+", 0])
    assert exact_quotient(target, divisor, 17) == _expand("0")


def test_remainder_zero_divisor_and_caps_decline():
    divisor = _expand(["0", "+", "1"])
    target = _expand([[["0", "+", "1"], "*", "0"], "+", 1])
    assert exact_quotient(target, divisor, 17) is None
    assert exact_quotient(target, {}, 17) is None
    assert exact_quotient({}, {}, 17) is None
    target = P.mul(divisor, _expand("0"), 17)
    for limits in (Limits(steps=0), Limits(terms=1), Limits(operations=0)):
        assert exact_quotient(target, divisor, 17, limits) is None


def test_solver_multiple_records_premise_and_preserves_contradiction_policy():
    s = PolySolver(VarTable(), declared=("x", "y"), constants=False)
    premise = [["x", "*", "x"], "+", "y"]
    s.add_premise(premise, "nonlinear")
    v = s.implies([premise, "*", [["x", "*", "y"], "+", 3]])
    assert isinstance(v, Implied) and v.rule == "polynomial-multiple"
    assert v.premises == ("nonlinear",)
    bad = PolySolver(VarTable(), declared=("x",), constants=False)
    bad.add_premise(0, "zero")
    bad.add_premise(1, "contradiction")
    assert isinstance(bad.implies(["x", "*", "x"]), Unknown)
    assert isinstance(bad.implies(1), Unknown)


def test_a_factor_does_not_follow_from_a_product():
    s = PolySolver(VarTable(), declared=("x", "y"), constants=False)
    s.add_premise(["x", "*", "y"], "product")
    assert isinstance(s.implies(["x", "*", "x"]), Unknown)
    assert isinstance(s.implies("x"), Unknown)


def test_random_small_field_certificates_hold_in_every_root_model():
    rng = random.Random(599271)
    p = 7
    monomials = [(), ((0, 1),), ((1, 1),), ((0, 2),), ((0, 1), (1, 1)), ((1, 2),)]
    successes = 0
    for trial in range(300):
        divisor = {m: c for m in monomials if (c := rng.randrange(p))}
        if not divisor:
            continue
        multiplier = {m: c for m in monomials if (c := rng.randrange(p))}
        target = P.mul(divisor, multiplier, p)
        if trial % 2:
            target = P.add(target, P.const(1, p), p)
        answer = exact_quotient(target, divisor, p)
        if answer is None:
            continue
        successes += 1
        assert P.mul(answer, divisor, p) == target
        for assignment in product(range(p), repeat=2):
            if _evaluate(divisor, assignment, p) == 0:
                assert _evaluate(target, assignment, p) == 0
    assert successes >= 150
