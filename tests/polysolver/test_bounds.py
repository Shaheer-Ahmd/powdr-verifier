"""Interval deductions checked against small-field models, without SMT."""

from itertools import product
import random

from src.polysolver import Implied, Unknown, VarTable
from src.polysolver.bounds import BoundPolySolver, linear_bounds


def test_digit_decomposition_and_provenance():
    s = BoundPolySolver(VarTable(), declared=["low", "high"])
    s.add_premise([["low", "+", [256, "*", "high"]], "-", 513], tag="digits")
    s.add_range("low", 0, 255, tag="low-byte")
    s.add_range("high", 0, 255, tag="high-byte")
    s.propagate()
    v = s.implies(["low", "-", 1])
    assert isinstance(v, Implied)
    assert {"digits", "low-byte", "high-byte"} <= set(v.solved)
    assert isinstance(s.implies(["high", "-", 2]), Implied)


def test_wrap_and_nonzero_residue_are_not_integer_equalities():
    # x+y=1 has both (0,1) and (10,2) in F_11. Treating it as an integer
    # equation would incorrectly deduce x<=1.
    assert linear_bounds({0: 1, 1: 1}, -1, {0: (0, 10), 1: (0, 10)}, 11) == {}
    assert linear_bounds({0: 1}, -1, {0: (2, 5)}, 11) == {}


def test_group_terms_use_one_member_and_include_missing_weight_zero():
    # 2*f+4*g+8*q=8; f,g,h exactly one, q in [0,1]. Only h and q can be on.
    ranges = {0: (0, 1), 1: (0, 1), 2: (0, 1), 3: (0, 1)}
    first = linear_bounds({0: 2, 1: 4, 3: 8}, -8, ranges, 101, [frozenset((0, 1, 2))])
    ranges.update(first)
    changes = linear_bounds({0: 2, 1: 4, 3: 8}, -8, ranges, 101, [frozenset((0, 1, 2))])
    assert changes[0] == changes[1] == (0, 0)


def test_random_small_field_narrowings_hold_for_every_model():
    rng = random.Random(50471)
    for with_group in (False, True):
        for _ in range(250):
            p = 11
            coefficients = {v: rng.randrange(1, p) for v in range(3)}
            constant = rng.randrange(p)
            if with_group:
                ranges = {
                    0: (0, 1),
                    1: (0, 1),
                    2: tuple(sorted(rng.sample(range(p), 2))),
                }
                groups = [frozenset((0, 1))]
            else:
                ranges = {v: tuple(sorted(rng.sample(range(p), 2))) for v in range(3)}
                groups = []
            changes = linear_bounds(coefficients, constant, ranges, p, groups)
            for assignment in product(
                *(range(lo, hi + 1) for lo, hi in ranges.values())
            ):
                if with_group and assignment[0] + assignment[1] != 1:
                    continue
                if (
                    constant
                    + sum(coefficients[v] * assignment[v] for v in coefficients)
                ) % p:
                    continue
                for v, (lo, hi) in changes.items():
                    assert lo <= assignment[v] <= hi


def test_range_tightening_requeues_a_previously_read_equation():
    s = BoundPolySolver(VarTable(), declared=["x", "y", "z"])
    s.add_premise([["x", "+", [256, "*", "y"]], "-", 513], tag="digits")
    s.add_range("x", 0, 1000, tag="wide")
    s.add_range("y", 0, 255, tag="byte-y")
    s.propagate()
    assert isinstance(s.implies(["x", "-", 1]), Unknown)
    s.add_range("x", 0, 255, tag="byte-x")
    s.propagate()
    assert isinstance(s.implies(["x", "-", 1]), Implied)


def test_expression_interval_is_a_proved_bound_under_definitions():
    s = BoundPolySolver(VarTable(), declared=["x"])
    s.add_range("x", 0, 255, tag="reference-byte")
    defs = s.make_defs({"complement": [255, "-", "x"]})
    bound = s.interval("complement", defs)
    assert bound is not None and (bound.lo, bound.hi) == (0, 255)
    assert "reference-byte" in bound.support
    assert s.interval([-1, "-", "x"]).lo == s.p - 256
    assert s.interval([-1, "-", "x"]).hi == s.p - 1
    assert s.interval([0, "-", "x"]) is None  # crosses the modular boundary


def test_expression_intervals_match_small_field_models():
    rng = random.Random(414)
    checked = 0
    for _ in range(120):
        s = BoundPolySolver(VarTable(), declared=["x", "y"], p=11, max_terms=10)
        ranges = [tuple(sorted(rng.sample(range(11), 2))) for _ in range(2)]
        for name, (lo, hi) in zip(("x", "y"), ranges):
            s.add_range(name, lo, hi, tag=name)
        a, b, c = [rng.randrange(11) for _ in range(3)]
        e = [[[a, "*", "x"], "+", [b, "*", "y"]], "+", c]
        bound = s.interval(e)
        if bound is None:
            continue
        checked += 1
        for x, y in product(*(range(lo, hi + 1) for lo, hi in ranges)):
            assert bound.lo <= (a * x + b * y + c) % 11 <= bound.hi
    assert checked > 5
