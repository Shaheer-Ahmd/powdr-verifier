"""Rule NZ: a factor whose interval holds no multiple of p is nonzero, so the others' product is 0."""

import random

import pytest

from src.polysolver import BABYBEAR, Implied, PolySolver, Quotient, Unknown, VarTable

from .test_spec import add, mul, sub

P = BABYBEAR
INV256 = pow(256, P - 2, P)


def solver(names, premises, ranges, p=P, **kw):
    s = PolySolver(VarTable(), declared=names, p=p, max_terms=min(64, p - 1), **kw)
    for tag, e in premises:
        s.add_premise(e, tag)
    for x, lo, hi in ranges:
        s.add_range(x, lo, hi, f"range:{x}")
    s.propagate()
    return s


def comparison(**kw):
    """(a - f) * (f + 256 - a) = 0 with a and f bytes: a less-than gadget's shape."""
    premise = mul(sub("a", "f"), sub(add("f", 256), "a"))
    return solver(["a", "f"], [("cmp", premise)], [("a", 0, 255), ("f", 0, 255)], **kw)


def test_the_comparison_example():
    # f + 256 - a lies in [1, 511]: never 0, so a = f.
    s = comparison()
    v = s.implies(sub("a", "f"))
    assert isinstance(v, Implied)
    assert {"cmp", "cmp:nz", "range:a", "range:f"} <= set(v.premises) | set(v.solved)
    assert s.nonzero_factor_premises == 1 and s.nonzero_facts == 1


def test_the_nonzero_factor_goes_into_the_index():
    # g = a / (f + 256 - a): with the factor in the nonzero index, rule U
    # proves g * (f + 256 - a) = a without a split.
    s = comparison()
    d = sub(add("f", 256), "a")
    defs = s.make_defs({"g": Quotient("a", d)})
    v = s.implies(sub(mul("g", d), "a"), defs)
    assert isinstance(v, Implied) and v.rule == "unit-cancel"
    assert {"range:a", "range:f"} <= set(v.premises)
    assert s.forks == 0
    # Without the rule the same query needs a split, and the d = 0 case fails.
    off = comparison(nonzero_factors=False)
    assert isinstance(off.implies(sub(mul("g", d), "a"), off.make_defs({"g": Quotient("a", d)})), Unknown)


def test_a_scaled_reading():
    # An adder's carry c = (a - b) / 256 is 0 or 1: c * (c - 1) = 0. Times
    # 256, c - 1 reads a - b - 256, in [-511, -1]: so c = 0, and a = b.
    c = mul(INV256, sub("a", "b"))
    s = solver(["a", "b"], [("carry", mul(c, sub(c, 1)))], [("a", 0, 255), ("b", 0, 255)])
    assert isinstance(s.implies(sub("a", "b")), Implied)


def test_an_interval_that_holds_p_is_not_enough():
    # x + 1 with x anywhere in [0, p - 1] lies in [1, p]: p is in there
    # (x = p - 1 makes it 0), so nothing follows for y.
    s = solver(["x", "y"], [("p", mul(add("x", 1), "y"))], [("x", 0, P - 1)])
    assert isinstance(s.implies("y"), Unknown)
    assert s.nonzero_facts == 0


def test_a_wide_interval_without_a_multiple_of_p():
    # x + y + 1 with x, y in [0, (p - 3) / 2] lies in [1, p - 2]: wider than
    # rule IB allows, but it holds no multiple of p.
    half = (P - 3) // 2
    s = solver(["x", "y", "z"], [("p", mul("z", add("x", "y", 1)))], [("x", 0, half), ("y", 0, half)])
    assert isinstance(s.implies("z"), Implied)


def test_a_factor_over_solved_variables():
    # w = f + 256 - a is solved first; the premise (a - f) * w reads the
    # same as the comparison under it, and the verdict names the solved equation.
    premises = [("cmp", mul(sub("a", "f"), "w")), ("wdef", sub("w", sub(add("f", 256), "a")))]
    s = solver(["a", "f", "w"], premises, [("a", 0, 255), ("f", 0, 255)])
    assert isinstance(s.implies(sub("a", "f")), Unknown)  # w has no range
    assert isinstance(s.add_solved("w", sub(add("f", 256), "a"), "w:def"), Implied)
    v = s.implies(sub("a", "f"))
    assert isinstance(v, Implied) and "w:def" in set(v.premises) | set(v.solved)


def test_contradiction_is_not_used():
    # (x + 1) * (y + 1) with x, y bytes: both factors are nonzero, so there
    # is no model. Counted; no premise is derived.
    s = solver(["x", "y"], [("p", mul(add("x", 1), add("y", 1)))], [("x", 0, 255), ("y", 0, 255)])
    assert s.nonzero_factor_contradictions == 1 and s.nonzero_factor_premises == 0


def test_switch():
    s = comparison(nonzero_factors=False)
    assert isinstance(s.implies(sub("a", "f")), Unknown)
    assert s.nonzero_factor_premises == 0 and not s._nonzero


@pytest.mark.parametrize("seed", range(100))
def test_sound_on_a_small_field(seed):
    # Over F_101: random products of affine factors over ranged x, y, z.
    # Every derived premise holds, and every entry of the nonzero index is
    # nonzero, in every model; every model stays inside the domains. One
    # factor of each premise vanishes at a random point of the ranges, so
    # there are models to check.
    p = 101
    rng = random.Random(seed)
    names = ["x", "y", "z"]
    ranges = {}
    for x in names:
        lo = rng.randrange(0, p)
        ranges[x] = (lo, min(p - 1, lo + rng.choice([1, 3, 10, 30])))
    point = {x: rng.randint(lo, hi) for x, (lo, hi) in ranges.items()}

    def factor():
        vs = rng.sample(names, rng.choice([1, 2]))
        return {x: rng.randrange(1, p) for x in vs}, rng.randrange(0, p)

    def vanishing(w):
        return w, -sum(c * point[x] for x, c in w.items()) % p

    premises = []
    for _ in range(rng.choice([1, 2])):
        fs = [factor() for _ in range(rng.choice([2, 3]))]
        j = rng.randrange(len(fs))
        fs[j] = vanishing(fs[j][0])
        premises.append(fs)

    def expr(w, c0):
        return add(c0, *(mul(c, x) for x, c in w.items()))

    def value(w, c0, m):
        return (c0 + sum(c * m[x] for x, c in w.items())) % p

    s = solver(names, [(f"p{i}", mul(*(expr(*f) for f in fs))) for i, fs in enumerate(premises)],
               [(x, lo, hi) for x, (lo, hi) in ranges.items()], p=p)
    models = [
        m
        for m in (
            {"x": a, "y": b, "z": c}
            for a in range(ranges["x"][0], ranges["x"][1] + 1)
            for b in range(ranges["y"][0], ranges["y"][1] + 1)
            for c in range(ranges["z"][0], ranges["z"][1] + 1)
        )
        if all(_product(fs, m, value, p) == 0 for fs in premises)
    ]
    assert point in models
    for prem in s._premises:
        if prem.basis:  # derived by rule NZ
            for m in models:
                assert _eval(prem.expr, m, p) == 0, (prem.expr, m, premises, ranges)
    for e, _ in s._nonzero:
        for m in models:
            got = sum(c * _monomial(s, mono, m) for mono, c in e.items()) % p
            assert got != 0, (e, m, premises, ranges)
    for x in names:
        d = s._domains[s.table.var(x)]
        assert all(d.lo <= m[x] <= d.hi for m in models), (x, d[:2], premises, ranges)


def _product(fs, m, value, p):
    out = 1
    for f in fs:
        out = out * value(*f, m) % p
    return out


def _eval(e, m, p):
    if isinstance(e, int):
        return e % p
    if isinstance(e, str):
        return m[e]
    a, op, b = e
    a, b = _eval(a, m, p), _eval(b, m, p)
    return {"+": a + b, "-": a - b, "*": a * b}[op] % p


def _monomial(s, mono, env):
    out = 1
    for v, e in mono:
        out *= env[s.table.name(v)] ** e
    return out
