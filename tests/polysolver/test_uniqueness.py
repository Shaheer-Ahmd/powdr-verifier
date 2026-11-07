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
            value = poly.substitute(
                q, lambda v, x=x, y=y, p=p: poly.const({0: x, 1: y}[v], p), p
            ).get((), 0)
            assert not interval_excludes(lo, hi, value, p)


def hierarchical(p=17, radix=4, high_width=None):
    names = ["low_x", "low_y", "high_x", "high_y", "base_low", "base_full"]
    s = PolySolver(
        VarTable(),
        names,
        p=p,
        max_terms=p - 1,
        constants=False,
        case_split=False,
        linear_combinations=False,
    )
    for suffix in ("x", "y"):
        low, high = f"low_{suffix}", f"high_{suffix}"
        lower = sub(low, "base_low")
        whole = sub(add(low, mul(radix, high)), "base_full")
        s.add_premise(mul(lower, sub(lower, radix)), f"low-{suffix}")
        s.add_premise(mul(whole, sub(whole, radix * radix)), f"full-{suffix}")
        s.add_range(low, 0, radix - 1, f"low-range-{suffix}")
        s.add_range(
            high,
            0,
            radix - 1 if high_width is None else high_width,
            f"high-range-{suffix}",
        )
    query = add(sub("low_x", "low_y"), mul(radix, sub("high_x", "high_y")))
    return s, query


def test_hierarchical_roots_use_a_proved_alias_without_mutating_the_source():
    s, query = hierarchical()
    before_solved = dict(s._solved)
    before_domains = {v: (d.lo, d.hi, d.values) for v, d in s._domains.items()}
    proof = s.implies(query)
    assert isinstance(proof, Implied) and proof.rule == "affine-uniqueness"
    assert {"low-x", "low-y", "full-x", "full-y"} <= set(proof.premises)
    assert before_solved == s._solved
    assert before_domains == {v: (d.lo, d.hi, d.values) for v, d in s._domains.items()}


def test_hierarchical_wide_high_limb_has_a_real_countermodel():
    s, query = hierarchical(high_width=4)
    assert isinstance(s.implies(query), Unknown)
    model = {
        "base_low": 0,
        "base_full": 0,
        "low_x": 0,
        "low_y": 0,
        "high_x": 0,
        "high_y": 4,
    }
    evaluate = lambda expression: poly.expand(
        expression, lambda n: poly.const(model[n], s.p), s.p
    )
    assert all(not evaluate(p.expr) for p in s._premises)
    assert evaluate(query)


def test_hierarchical_certificates_hold_for_all_small_field_reference_models():
    for p, radix in ((5, 2), (7, 2), (11, 3)):
        s, query = hierarchical(p, radix)
        assert isinstance(s.implies(query), Implied)
        models = 0
        for low_x, low_y, high_x, high_y in itertools.product(range(radix), repeat=4):
            for base_low, base_full in itertools.product(range(p), repeat=2):
                lower = [low_x - base_low, low_y - base_low]
                whole = [
                    low_x + radix * high_x - base_full,
                    low_y + radix * high_y - base_full,
                ]
                if any(d * (d - radix) % p for d in lower):
                    continue
                if any(d * (d - radix * radix) % p for d in whole):
                    continue
                models += 1
                assert (low_x - low_y + radix * (high_x - high_y)) % p == 0
        assert models
