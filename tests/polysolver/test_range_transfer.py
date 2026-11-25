"""Rule RT: once x = t is accepted, x's domain carries over to t."""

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


def dom(s, x):
    d = s._domains.get(s.table.var(x))
    return None if d is None else (d.lo, d.hi, d.values)


def test_the_example():
    # A byte x is replaced by y: y is a byte (the lookup y < 256 holds).
    # IB off: its open end would range y from the premise x - y already.
    s = solver(["x", "y"], [("p", sub("x", "y"))], [("x", 0, 255)], integer_bounds=False)
    assert isinstance(s.bounded("y", 255), Unknown)
    assert isinstance(s.add_solved("x", "y", "hint:x"), Implied)
    v = s.bounded("y", 255)
    assert isinstance(v, Implied)
    assert dom(s, "y") == (0, 255, None)
    assert {"range:x", "hint:x"} <= set(s._domains[s.table.var("y")].tags)
    assert s.ranges_carried == 1


def test_a_shift():
    # x in [10, 20], x = y + 3: y in [7, 17].
    s = solver(["x", "y"], [("p", sub("x", add("y", 3)))], [("x", 10, 20)])
    s.add_solved("x", add("y", 3), "hint:x")
    assert dom(s, "y") == (7, 17, None)


def test_a_mirror():
    # x in [10, 20], x = 30 - y: y in [10, 20].
    s = solver(["x", "y"], [("p", sub("x", sub(30, "y")))], [("x", 10, 20)])
    s.add_solved("x", sub(30, "y"), "hint:x")
    assert dom(s, "y") == (10, 20, None)


def test_a_shift_that_wraps_declines():
    # x in [0, 255], x = y + 3: y = x - 3 is p - 3 when x = 0. No range.
    s = solver(["x", "y"], [("p", sub("x", add("y", 3)))], [("x", 0, 255)])
    s.add_solved("x", add("y", 3), "hint:x")
    assert dom(s, "y") is None
    assert s.ranges_carried == 0


def test_a_finite_set_carries_value_by_value():
    # x in {0, 1, 2}, x = y + 5: y in {p - 5, p - 4, p - 3}, wrap or not.
    s = solver(["x", "y"], [("set", mul("x", sub("x", 1), sub("x", 2))),
                            ("p", sub("x", add("y", 5)))], [])
    s.add_solved("x", add("y", 5), "hint:x")
    assert dom(s, "y") == (P - 5, P - 3, frozenset({P - 5, P - 4, P - 3}))


def test_several_variables_get_a_fresh_name():
    # x in [0, 3], x = y + z: a fresh name for y + z keeps [0, 3]. Once y and
    # z are bytes, rule IB reads it: y, z in [0, 3].
    s = solver(["x", "y", "z"], [("p", sub("x", add("y", "z")))], [("x", 0, 3)])
    s.add_solved("x", add("y", "z"), "hint:x")
    s.add_range("y", 0, 255, "range:y")
    s.add_range("z", 0, 255, "range:z")
    s.propagate()
    assert dom(s, "y")[:2] == (0, 3) and dom(s, "z")[:2] == (0, 3)
    # Without the rule x's range is lost: y + z - y - z says nothing.
    off = solver(["x", "y", "z"], [("p", sub("x", add("y", "z")))], [("x", 0, 3)],
                 range_transfer=False)
    off.add_solved("x", add("y", "z"), "hint:x")
    off.add_range("y", 0, 255, "range:y")
    off.add_range("z", 0, 255, "range:z")
    off.propagate()
    assert dom(off, "y")[:2] == (0, 255)


def test_switch():
    s = solver(["x", "y"], [("p", sub("x", "y"))], [("x", 0, 255)], range_transfer=False,
               integer_bounds=False)  # IB's open end would range y from the premise
    s.add_solved("x", "y", "hint:x")
    assert dom(s, "y") is None and s.ranges_carried == 0


@pytest.mark.parametrize("seed", range(100))
def test_sound_on_a_small_field(seed):
    # Over F_101: x has a range or a finite set, and x = a*y + b (+ c*z) is
    # accepted. Every model (x from y and z, within x's domain and the
    # ranges of y and z) stays inside every domain, the fresh names' too.
    p = 101
    rng = random.Random(seed)
    lo = rng.randrange(0, p)
    hi = min(p - 1, lo + rng.choice([0, 2, 10, 40, 100]))
    values = None
    if rng.random() < 0.3:
        values = sorted(rng.sample(range(p), rng.choice([2, 3])))
    a = rng.choice([1, p - 1, rng.randrange(1, p)])
    b = rng.randrange(0, p)
    c = rng.choice([0, 0, rng.randrange(1, p)])
    t = add(mul(a, "y"), b, *([mul(c, "z")] if c else []))
    premises = [("p", sub("x", t))]
    if values:
        premises.append(("set", mul(*(sub("x", v) for v in values))))
    yz = {"y": (0, p - 1), "z": (0, p - 1)}
    ranges = [] if values else [("x", lo, hi)]
    if rng.random() < 0.5:
        ylo = rng.randrange(0, p)
        yz["y"] = (ylo, min(p - 1, ylo + rng.choice([5, 30])))
        ranges.append(("y", *yz["y"]))
    s = solver(["x", "y", "z"], premises, ranges, p=p)
    s.add_solved("x", t, "hint:x")
    s.propagate()

    def in_x(v):
        return v in values if values else lo <= v <= hi

    models = []
    for y in range(yz["y"][0], yz["y"][1] + 1):
        for z in range(p) if c else [0]:
            x = (a * y + b + c * z) % p
            if in_x(x):
                models.append({"x": x, "y": y, "z": z})
    for v, d in s._domains.items():
        name = s.table.name(v)
        for m in models:
            got = m[name] if name in m else (a * m["y"] + b + c * m["z"]) % p  # a fresh name for t
            assert d.lo <= got <= d.hi and (d.values is None or got in d.values), (name, d[:3], m)
