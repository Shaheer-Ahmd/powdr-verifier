"""Rule L: G * (t_1 + ... + t_n) is implied when every G * t_j is."""
from functools import reduce

from src.polysolver import Implied, PolySolver, Unknown, VarTable


def add(*es):
    return reduce(lambda a, b: [a, "+", b], es)


def mul(*es):
    return reduce(lambda a, b: [a, "*", b], es)


def sub(a, b):
    return [a, "-", b]


def solver(given, premises):
    s = PolySolver(VarTable(), declared=given)
    for i, e in enumerate(premises):
        s.add_premise(e, tag=f"p{i}")
    return s


A = ["a0", "a1", "a2", "a3"]
OFF = sub(1, "c")  # 1 - cmp


def test_is_zero_sum_is_a_sum_of_premises():
    # (1 - c)*a_i for each i gives (1 - c)*(a0 + a1 + a2 + a3); no ranges needed.
    s = solver({*A, "c"}, [mul(OFF, a) for a in A])
    v = s.implies(mul(OFF, add(*A)))
    assert isinstance(v, Implied) and v.rule == "sum-split"
    assert v.premises == ("p0", "p1", "p2", "p3")


def test_a_missing_summand_is_not_implied():
    s = solver({*A, "c"}, [mul(OFF, a) for a in A[:3]])
    assert isinstance(s.implies(mul(OFF, add(*A))), Unknown)


def test_signs_weights_and_factor_order():
    s = solver({*A, "c"}, [mul(OFF, a) for a in A])
    q = mul(sub(add("a0", mul(2, "a1")), "a2"), OFF)  # (a0 + 2*a1 - a2) * (1 - c)
    assert s.implies(q).rule == "sum-split"


def test_two_levels():
    # (a + b)*(x + y) from the four products: split one sum, then the other.
    s = solver({"a", "b", "x", "y"}, [mul(u, v) for u in "ab" for v in "xy"])
    assert s.implies(mul(add("a", "b"), add("x", "y"))).rule == "sum-split"


def test_a_plain_sum_of_premises():
    # x*y + z*w: no single premise has this normal form; each term is one.
    s = solver({"x", "y", "z", "w"}, [mul("x", "y"), mul("z", "w")])
    v = s.implies(add(mul("x", "y"), mul("z", "w")))
    assert v.rule == "sum-split" and v.premises == ("p0", "p1")
