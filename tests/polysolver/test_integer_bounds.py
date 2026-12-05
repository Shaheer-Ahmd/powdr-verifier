"""Rule IB: a linear premise over ranged variables that cannot wrap holds over the integers."""

import itertools
import random

import pytest

from src.polysolver import BABYBEAR, Implied, PolySolver, Unknown, VarTable

from .test_spec import add, mul, sub

P = BABYBEAR


def solver(names, premises, ranges, p=P, **kw):
    s = PolySolver(VarTable(), declared=names, p=p, max_terms=min(64, p - 1), **kw)
    for tag, e in premises:
        s.add_premise(e, tag)
    for x, lo, hi in ranges:
        s.add_range(x, lo, hi, f"range:{x}")
    s.propagate()
    return s


def span(s, x):
    lo, hi, _ = s.interval(x)
    return lo, hi


def test_the_docstring_example():
    # _rule_ib's: x + 2y - 5 = 0, x in [0, 3], y in [0, 255]: y in [1, 2],
    # then x in [1, 3] (the models are x = 3, y = 1 and x = 1, y = 2).
    s = solver(["x", "y"], [("p", sub(add("x", mul(2, "y")), 5))], [("x", 0, 3), ("y", 0, 255)])
    assert span(s, "y") == (1, 2) and span(s, "x") == (1, 3)


def test_immediate_digits():
    # c0 + 256 c1 + 65536 c2 = 16776736 with c0, c1 bytes and c2 in {0, 255}:
    # the base-256 digits of the immediate.
    names = ["c0", "c1", "c2"]
    premises = [
        ("imm", sub(add("c0", mul(256, "c1"), mul(65536, "c2")), 16776736)),
        ("c2", mul("c2", sub("c2", 255))),
    ]
    s = solver(names, premises, [("c0", 0, 255), ("c1", 0, 255)])
    for x, v in (("c2", 255), ("c1", 254), ("c0", 32)):
        verdict = s.implies(sub(x, v))
        assert isinstance(verdict, Implied), x
    assert {"imm", "range:c0", "range:c1"} <= set(s.implies(sub("c0", 32)).solved)
    assert s.integer_bound_narrowings > 0


def test_timestamp_split():
    # d0 + 2^17 d1 = 300000 with d0 < 2^17 and d1 < 2^12.
    s = solver(["d0", "d1"], [("ts", sub(add("d0", mul(1 << 17, "d1")), 300000))],
               [("d0", 0, (1 << 17) - 1), ("d1", 0, (1 << 12) - 1)])
    assert isinstance(s.implies(sub("d1", 2)), Implied)
    assert isinstance(s.implies(sub("d0", 300000 - 2 * (1 << 17))), Implied)


def test_rounding_inwards():
    # 2a = 5 + b, b in [0, 1]: 2a in [5, 6], so a = 3 and then b = 1.
    s = solver(["a", "b"], [("p", sub(mul(2, "a"), add("b", 5)))], [("a", 0, 255), ("b", 0, 1)])
    assert isinstance(s.implies(sub("a", 3)), Implied)
    assert isinstance(s.implies(sub("b", 1)), Implied)


def test_negative_weight():
    # a - b = 10 with a in [0, 15]: a in [10, 15], b in [0, 5].
    s = solver(["a", "b"], [("p", sub(sub("a", "b"), 10))], [("a", 0, 15), ("b", 0, 255)])
    assert span(s, "a") == (10, 15) and span(s, "b") == (0, 5)


def test_a_scaled_reading():
    # 1/2 a + 1/2 b = 3 reads as huge coefficients; k = 2 gives a + b = 6.
    half = pow(2, P - 2, P)
    s = solver(["a", "b"], [("p", sub(add(mul(half, "a"), mul(half, "b")), 3))],
               [("a", 0, 255), ("b", 4, 255)])
    assert span(s, "a") == (0, 2) and span(s, "b") == (4, 6)


def test_ripples_through_a_chain():
    # x = y + 1, y = z + 1, z in [0, 3] and x in [5, 100]: y <= 4, so x = 5,
    # and back along the chain y = 4 and z = 3.
    s = solver(["x", "y", "z"], [("xy", sub("x", add("y", 1))), ("yz", sub("y", add("z", 1)))],
               [("x", 5, 100), ("y", 0, 255), ("z", 0, 3)])
    assert isinstance(s.implies(sub("x", 5)), Implied)
    assert isinstance(s.implies(sub("z", 3)), Implied)


@pytest.mark.parametrize(
    "premise, ranges",
    [
        (sub(add("a", "b"), 5), [("a", 0, P - 1), ("b", 0, 255)]),  # may wrap: a = p - 1, b = 6
        (sub(add("a", "b"), 5), [("a", 0, 255)]),  # b has no range
        (sub(mul("a", "b"), 5), [("a", 0, 255), ("b", 0, 255)]),  # not linear
    ],
    ids=["wraps", "unranged", "nonlinear"],
)
def test_declines(premise, ranges):
    s = solver(["a", "b"], [("p", premise)], ranges)
    assert s.integer_bound_narrowings == 0
    assert isinstance(s.implies(sub("a", 5)), Unknown)


def test_contradiction_is_not_used():
    # a + b + 1 = 0 over bytes has no model: nothing is narrowed.
    s = solver(["a", "b"], [("p", add("a", "b", 1))], [("a", 0, 255), ("b", 0, 255)])
    assert s.integer_bound_contradictions == 1 and s.integer_bound_narrowings == 0
    assert span(s, "a") == (0, 255)


def test_switch():
    s = solver(["a", "b"], [("p", sub(add("a", "b"), 510))], [("a", 0, 255), ("b", 0, 255)],
               integer_bounds=False)
    assert s.integer_bound_narrowings == 0 and span(s, "a") == (0, 255)
    s = solver(["a", "b"], [("p", sub(add("a", "b"), 510))], [("a", 0, 255), ("b", 0, 255)])
    assert isinstance(s.implies(sub("a", 255)), Implied)


def _models(p, names, premises, ranges):
    """Every assignment within the ranges (each name ranged) that zeroes every linear premise."""
    boxes = [range(ranges[x][0], ranges[x][1] + 1) for x in names]
    for point in itertools.product(*boxes):
        env = dict(zip(names, point))
        if all((c0 + sum(c * env[x] for x, c in w.items())) % p == 0 for w, c0 in premises):
            yield env


@pytest.mark.parametrize("seed", range(40))
def test_sound_on_a_small_field(seed):
    # Random linear premises over F_101 with small ranges: every model stays
    # inside the narrowed ranges.
    p = 101
    rng = random.Random(seed)
    names = ["x", "y", "z"]
    ranges = {}
    for x in names:
        lo = rng.randrange(0, p)
        ranges[x] = (lo, min(p - 1, lo + rng.choice([1, 3, 10, 40, 100])))
    premises = []
    for _ in range(rng.choice([1, 2])):
        vs = rng.sample(names, rng.choice([2, 3]))
        premises.append(({x: rng.randrange(1, p) for x in vs}, rng.randrange(0, p)))

    def expr(w, c0):
        return add(c0, *(mul(c, x) for x, c in w.items()))

    s = solver(names, [(f"p{i}", expr(w, c0)) for i, (w, c0) in enumerate(premises)],
               [(x, lo, hi) for x, (lo, hi) in ranges.items()], p=p)
    models = list(_models(p, names, premises, ranges))
    # Invariant I: every model satisfies every domain and solved equation.
    for x in names:
        v = s.table.var(x)
        d = s._domains[v]
        assert all(d.lo <= m[x] <= d.hi for m in models), (x, d[:2], premises, ranges)
        value = s._solved.get(v)
        if value is not None:
            for m in models:
                got = sum(c * _monomial(s, mono, m) for mono, c in value.items()) % p
                assert got == m[x], (x, value, m)


def _monomial(s, mono, env):
    out = 1
    for v, e in mono:
        out *= env[s.table.name(v)] ** e
    return out


# ------------------------------------------------------------ groups

BITS = [f"b{i}" for i in range(8)]
LIMBS = [f"l{j}" for j in range(4)]


def shift_amount(marker_ranges=False, **kw):
    """A right shift by 31: 32 q = 31 - bit - 8 limb, with one-hot markers.

    bit = sum i * b_i and limb = sum j * l_j, each marker group sums to 1,
    and q in [0, 7] (the range check on the quotient).
    """
    premises = [(f"bool:{x}", mul(x, sub(x, 1))) for x in BITS + LIMBS]
    premises += [("bits", sub(add(*BITS), 1)), ("limbs", sub(add(*LIMBS), 1))]
    amount = add(*(mul(i, b) for i, b in enumerate(BITS) if i),
                 *(mul(8 * j, l) for j, l in enumerate(LIMBS) if j))
    premises.append(("shift", sub(add(mul(32, "q"), amount), 31)))
    ranges = [("q", 0, 7)] + ([(x, 0, 1) for x in BITS + LIMBS] if marker_ranges else [])
    return solver(BITS + LIMBS + ["q"], premises, ranges, **kw)


def test_groups_pin_the_shift_markers():
    # q = 0 (32 q <= 31), so bit + 8 limb = 31: limb is 3 (8 limb in [24, 31])
    # and bit is 7.
    s = shift_amount()
    for x, v in (("q", 0), ("b7", 1), ("l3", 1), ("b0", 0), ("l0", 0)):
        assert isinstance(s.implies(sub(x, v)), Implied), x
    assert {"bits", "limbs", "shift"} <= set(s.implies(sub("b7", 1)).solved)


def test_without_groups_the_markers_stay_open():
    # The markers in [0, 1] one by one: q = 0, but bit + 8 limb = 31 has many fits.
    s = shift_amount(marker_ranges=True, one_hot=False)
    assert isinstance(s.implies("q"), Implied)
    assert isinstance(s.implies(sub("b7", 1)), Unknown)


def test_a_member_outside_the_range_is_off():
    # exactly one of f, g, h; 2 f + 5 g + 9 h + y = 6 with y in [0, 3]: the
    # term is in [3, 6], so only g (5) fits: g = 1, f = h = 0, y = 1.
    fl = ["f", "g", "h"]
    premises = [(f"bool:{x}", mul(x, sub(x, 1))) for x in fl]
    premises += [("one", sub(add(*fl), 1)),
                 ("sum", sub(add(mul(2, "f"), mul(5, "g"), mul(9, "h"), "y"), 6))]
    s = solver(fl + ["y"], premises, [("y", 0, 3)])
    for x, v in (("g", 1), ("f", 0), ("h", 0), ("y", 1)):
        assert isinstance(s.implies(sub(x, v)), Implied), x


@pytest.mark.parametrize("seed", range(40))
def test_groups_sound_on_a_small_field(seed):
    # Over F_101: a group of three flags and a ranged y in a random linear
    # premise. Every model stays inside the narrowed domains.
    p = 101
    rng = random.Random(seed)
    fl = ["f", "g", "h"]
    lo = rng.randrange(0, 60)
    ranges = {"y": (lo, lo + rng.choice([0, 2, 5, 20, 40]))}
    w = {x: rng.randrange(0, p) for x in fl + ["y"]}
    w["y"] = w["y"] or 1
    c0 = rng.randrange(0, p)
    premises = [(f"bool:{x}", mul(x, sub(x, 1))) for x in fl]
    premises += [("one", sub(add(*fl), 1)),
                 ("sum", add(c0, *(mul(c, x) for x, c in w.items() if c)))]
    s = solver(fl + ["y"], premises, [("y", *ranges["y"])], p=p)
    models = []
    for on in fl:
        for y in range(ranges["y"][0], ranges["y"][1] + 1):
            env = {x: int(x == on) for x in fl} | {"y": y}
            if (c0 + sum(c * env[x] for x, c in w.items())) % p == 0:
                models.append(env)
    for x in fl + ["y"]:
        d = s._domains.get(s.table.var(x))
        if d is not None:
            assert all(d.lo <= m[x] <= d.hi for m in models), (x, d[:2], w, c0, ranges)
        value = s._solved.get(s.table.var(x))
        if value is not None:
            for m in models:
                got = sum(c * _monomial(s, mono, m) for mono, c in value.items()) % p
                assert got == m[x], (x, value, m)


# ------------------------------------------------------------ ranges on expressions


def test_a_range_on_an_expression_narrows_its_variables():
    # x + 2y in [0, 3] with bytes x, y: y in [0, 1] and x in [0, 3] (by IB).
    s = solver(["x", "y"], [], [("x", 0, 255), ("y", 0, 255)])
    name = s.add_range_of(add("x", mul(2, "y")), 0, 3, "chk")
    s.propagate()
    assert name.startswith("#range:") and span(s, "y") == (0, 1) and span(s, "x") == (0, 3)
    assert "chk" in s._domains[s.table.var("y")].tags
    # A bare name gets the range itself.
    assert s.add_range_of("x", 0, 2, "chk2") == "x" and span(s, "x") == (0, 2)


def test_a_range_on_an_expression_needs_declared_variables_and_gets_its_own_name():
    s = solver(["x", "y"], [], [])
    with pytest.raises(Exception):
        s.add_range_of(add("x", "z"), 0, 3, "chk")  # z is not the caller's
    first = s.add_range_of(add("x", "y"), 0, 3, "chk")
    # The same tag for another expression: a name of its own, with a suffix.
    second = s.add_range_of(add("x", mul(2, "y")), 0, 3, "chk")
    assert first == "#range:chk" and second.startswith("#range:chk@") and second != first
    # The same expression again, under another tag: its name already holds it.
    assert s.add_range_of(add("y", "x"), 0, 2, "chk2") == first and span(s, first) == (0, 2)


def test_shift_markers_from_a_range_check_on_the_amount():
    # As 2100224: the quotient (31 - bit - 8 limb) / 32 is range-checked to 3
    # bits; no column holds it.
    inv32 = pow(32, P - 2, P)
    premises = [(f"bool:{x}", mul(x, sub(x, 1))) for x in BITS + LIMBS]
    premises += [("bits", sub(add(*BITS), 1)), ("limbs", sub(add(*LIMBS), 1))]
    amount = add(*(mul(i, b) for i, b in enumerate(BITS) if i),
                 *(mul(8 * j, l) for j, l in enumerate(LIMBS) if j))
    s = solver(BITS + LIMBS, premises, [])
    s.add_range_of(mul(inv32, sub(31, amount)), 0, 7, "lookup")
    s.propagate()
    for x, v in (("b7", 1), ("l3", 1), ("b0", 0)):
        assert isinstance(s.implies(sub(x, v)), Implied), x


# ------------------------------------------------------------ the open end

INV4 = pow(4, P - 2, P)


@pytest.fixture
def everywhere(monkeypatch):
    # The rule itself, on any premise: by default (a policy) the open end reads
    # only premises that mention a fresh name.
    from src.polysolver import solver as S

    monkeypatch.setattr(S, "OPEN_END_EVERYWHERE", True)


def test_open_end_policy_reads_fresh_names_only():
    # r - v + 1 = 0 over a caller's r: not read by default; the same through
    # add_range_of's fresh name: read.
    s = solver(["r", "v"], [("p", add(sub("r", "v"), 1))], [("r", 0, 255)])
    assert s.table.var("v") not in s._domains and s.integer_bound_open_ends == 0


def test_open_end_gives_the_last_variable_a_range(everywhere):
    # r - v + 1 = 0 with r in [0, 255]: v = r + 1 lies in [1, 256].
    s = solver(["r", "v"], [("p", add(sub("r", "v"), 1))], [("r", 0, 255)])
    assert span(s, "v") == (1, 256) and s.integer_bound_open_ends == 1
    assert "p" in s._domains[s.table.var("v")].tags


def test_open_end_reads_the_premise_scaled(everywhere):
    # r = (y - 3) / 4, as a range check on (y - 3) / 4 writes it, with r in
    # [0, 16383]: y = 4 r + 3 lies in [3, 65535].
    s = solver(["r", "y"], [("p", sub("r", mul(INV4, sub("y", 3))))], [("r", 0, 16383)])
    assert span(s, "y") == (3, 65535)


def test_open_end_through_a_range_on_an_expression():
    # The caller's v - 1 in [0, 255] (add_range_of): its fresh name's premise
    # gives v in [1, 256].
    s = PolySolver(VarTable(), declared=["v"])
    s.add_range_of(sub("v", 1), 0, 255, "lookup")
    s.propagate()
    assert span(s, "v") == (1, 256)


def test_open_end_with_a_group_term(everywhere):
    # v = 2a + 5b + 9c over the one-hot group {a, b, c}: v in [2, 9].
    premises = [(f"bool:{x}", mul(x, sub(x, 1))) for x in "abc"]
    premises += [("group", sub(add("a", "b", "c"), 1)),
                 ("v", sub("v", add(mul(2, "a"), mul(5, "b"), mul(9, "c"))))]
    s = solver(["a", "b", "c", "v"], premises, [])
    assert span(s, "v") == (2, 9)


@pytest.mark.parametrize(
    "premise, ranges",
    [
        (sub("r", add("v", 1)), [("r", 0, 255)]),  # v = r - 1 in [-1, 254]: v may be p - 1
        (sub("r", add("v", "w")), [("r", 0, 255)]),  # two variables without a range
        (sub("r", add("v", 1)), [("r", 0, P - 1)]),  # says nothing
    ],
    ids=["crosses", "two-open", "full"],
)
def test_open_end_declines(premise, ranges, everywhere):
    s = solver(["r", "v", "w"], [("p", premise)], ranges)
    assert s.table.var("v") not in s._domains and s.integer_bound_open_ends == 0


def test_open_end_switch(everywhere):
    s = solver(["r", "v"], [("p", add(sub("r", "v"), 1))], [("r", 0, 255)], integer_bounds=False)
    assert s.table.var("v") not in s._domains


@pytest.mark.parametrize("seed", range(200))
def test_open_end_sound_on_a_small_field(seed, everywhere):
    # Over F_101: a random linear premise over ranged x, y and an unranged z.
    # Every model (z anywhere in F_101) stays inside z's range, if it got one.
    p = 101
    rng = random.Random(seed)
    ranges = {}
    for x in ("x", "y"):
        lo = rng.randrange(0, p)
        ranges[x] = (lo, min(p - 1, lo + rng.choice([0, 1, 3, 10, 40])))
    w = {x: rng.randrange(1, p) for x in rng.sample(["x", "y"], rng.choice([1, 2]))}
    w["z"] = rng.choice([1, p - 1, rng.randrange(1, p)])
    c0 = rng.randrange(0, p)
    premise = add(c0, *(mul(c, x) for x, c in w.items()))
    s = solver(["x", "y", "z"], [("p", premise)], [(x, lo, hi) for x, (lo, hi) in ranges.items()], p=p)
    d = s._domains.get(s.table.var("z"))
    solved = s._solved.get(s.table.var("z"))
    for x_ in range(ranges["x"][0], ranges["x"][1] + 1):
        for y_ in range(ranges["y"][0], ranges["y"][1] + 1):
            for z_ in range(p):
                env = {"x": x_, "y": y_, "z": z_}
                if (c0 + sum(c * env[v] for v, c in w.items())) % p:
                    continue
                if d is not None:
                    assert d.lo <= z_ <= d.hi, (d[:2], w, c0, ranges)
                if solved is not None:
                    got = sum(c * _monomial(s, mono, env) for mono, c in solved.items()) % p
                    assert got == z_, (solved, w, c0, ranges)
