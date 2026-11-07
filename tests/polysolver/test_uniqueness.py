"""Affine-root uniqueness requires independent, proved narrow domains."""

import itertools
import random

from src.polysolver import Implied, PolySolver, Unknown, VarTable, poly
from src.polysolver.uniqueness import (
    bounded_uniqueness,
    integer_interval,
    interval_excludes,
)


def add(a, b):
    return [a, "+", b]


def sub(a, b):
    return [a, "-", b]


def mul(a, b):
    return [a, "*", b]


def example(width=3, different_base=False, nonlinear=False, scaled=False):
    s = PolySolver(
        VarTable(),
        ["a", "b", "x", "y", "u", "v", "f", "g"],
        p=101,
        max_terms=100,
        constants=False,
        case_split=False,
        linear_combinations=False,
    )
    base = mul("b", "b") if nonlinear else "b"
    for variable in ("x", "y"):
        d = sub(variable, base)
        if variable == "y" and different_base:
            d = sub(d, 1)
        first, second = d, sub(d, 16)
        if scaled:
            # Preserve two written affine factors with independently scaled coefficients.
            first = sub(mul(2, variable), mul(2, base))
            second = sub(sub(mul(3, variable), mul(3, base)), 48)
        s.add_premise(mul(first, second), variable + "-roots")
    for parameter in ("f", "g"):
        s.add_premise(
            mul(
                mul(parameter, sub(parameter, 1)),
                mul(sub(parameter, 2), sub(parameter, 3)),
            ),
            parameter + "-domain",
        )
    for variable in ("u", "v"):
        s.add_range(variable, 0, width, variable + "-range")
    s.add_premise(sub("x", add(mul(4, "u"), "f")), "x-rewrite")
    s.add_premise(sub("y", add(mul(4, "v"), "g")), "y-rewrite")
    return s


def test_two_roots_become_unique_under_independent_bounded_rewrites():
    s = example()
    proof = s.implies_equal("x", "y")
    assert isinstance(proof, Implied) and proof.rule == "affine-uniqueness"
    assert {
        "x-roots",
        "y-roots",
        "x-rewrite",
        "y-rewrite",
        "f-domain",
        "g-domain",
        "u-range",
        "v-range",
    } <= set(proof.premises)


def test_nonlinear_shared_base_cancels_without_being_bounded():
    assert example(nonlinear=True).implies_equal("x", "y").rule == "affine-uniqueness"


def test_independent_scalar_multiples_of_factors_are_safe():
    assert example(scaled=True).implies_equal("x", "y").rule == "affine-uniqueness"


def test_wide_ranges_leave_a_real_distinct_root_model():
    s = example(width=4)
    assert isinstance(s.implies_equal("x", "y"), Unknown)
    model = {"b": 0, "x": 0, "y": 16, "u": 0, "v": 4, "f": 0, "g": 0}
    assert all(
        not poly.expand(p.expr, lambda n: poly.const(model[n], 101), 101)
        for p in s._premises
    )


def test_different_shared_base_does_not_prove_equality():
    assert isinstance(example(different_base=True).implies_equal("x", "y"), Unknown)


def test_budget_exhaustion_is_unknown():
    s = example()
    key = poly.zkey(poly.expand(sub("x", "y"), s._plain, s.p), s.p)
    assert bounded_uniqueness(s, key, max_pairs=0) is None
    assert bounded_uniqueness(s, key, max_rewrites=0) is None
    assert bounded_uniqueness(s, key, max_interval_terms=0) is None


def test_interval_exclusion_matches_enumeration_across_wraps():
    for p in (5, 7, 11):
        for lo in range(-2 * p, 2 * p):
            for hi in range(lo, min(lo + p + 2, 2 * p)):
                for value in range(p):
                    assert interval_excludes(lo, hi, value, p) == (
                        not any(i % p == value for i in range(lo, hi + 1))
                    )


def test_integer_interval_preserves_all_small_field_values():
    rng = random.Random(801)
    for _ in range(200):
        p = rng.choice((5, 7, 11))
        a, b = sorted(rng.sample(range(p), 2))
        c, d = sorted(rng.sample(range(p), 2))
        ranges = {0: (a, b), 1: (c, d)}
        q = {
            (): rng.randrange(p),
            ((0, 1),): rng.randrange(p),
            ((1, 2),): rng.randrange(p),
            ((0, 1), (1, 1)): rng.randrange(p),
        }
        interval = integer_interval(q, ranges, p)
        assert interval is not None
        lo, hi = interval
        for x, y in itertools.product(range(a, b + 1), range(c, d + 1)):
            value = poly.substitute(q, lambda v: poly.const({0: x, 1: y}[v], p), p).get(
                (), 0
            )
            assert not interval_excludes(lo, hi, value, p)
