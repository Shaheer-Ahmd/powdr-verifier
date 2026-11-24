"""Rule QC: a query that holds in every case of its finite-set variables holds."""

import itertools
import random

import pytest

from src.polysolver import BABYBEAR, Implied, PolySolver, Unknown, VarTable

from .test_spec import add, mul, sub

P = BABYBEAR
HALF = (P + 1) // 2
FLAGS = ["f0", "f1", "f2", "f3"]


def solver(names, premises, ranges=(), p=P, **kw):
    s = PolySolver(VarTable(), declared=names, p=p, max_terms=min(64, p - 1), **kw)
    for tag, e in premises:
        s.add_premise(e, tag)
    for x, lo, hi in ranges:
        s.add_range(x, lo, hi, f"range:{x}")
    s.propagate()
    return s


def alignment(**kw):
    """Load flags f0..f3 in {0, 1, 2} with f0 + f1 + f2 + f3/2 = 1: four cases,
    (1,0,0,0), (0,1,0,0), (0,0,1,0) and (0,0,0,2), one nonzero flag in each."""
    premises = [(f"set:{f}", mul(f, sub(f, 1), sub(f, 2))) for f in FLAGS]
    premises.append(("align", sub(add("f0", "f1", "f2", mul(HALF, "f3")), 1)))
    return solver(FLAGS + ["y", "z"], premises, **kw)


PRODUCTS = add(mul(2, "f0", "f2"), mul("f1", "f2"), mul(2, "f1", "f3"), mul(3, "f2", "f3"))


def test_the_alignment_example():
    # 2099680's obligation: every product of two flags is 0 in every case.
    s = alignment()
    v = s.implies(PRODUCTS)
    assert isinstance(v, Implied) and v.rule == "qc-split"
    assert {"align", "set:f0", "set:f3"} <= set(v.premises)
    assert s.query_splits == 1 and s.query_split_proved == 1


def test_a_case_where_it_fails():
    # f0 - f1 is 1 in the case (1, 0, 0, 0): not implied.
    s = alignment()
    assert isinstance(s.implies(sub("f0", "f1")), Unknown)
    assert s.query_split_proved == 0


def test_what_a_case_leaves_is_decided_by_the_rest():
    # f * (y - z) with f in {0, 1} and the premise y - z: the case f = 0
    # leaves 0, the case f = 1 leaves y - z, which rule N proves.
    s = solver(["f", "y", "z"], [("set:f", mul("f", sub("f", 1))), ("yz", sub("y", "z"))])
    v = s.implies(mul("f", sub("y", "z")))
    assert isinstance(v, Implied) and v.rule == "qc-split" and "yz" in v.premises


def test_a_contradiction_is_not_used():
    # f, g in {0, 1} and f + g = 3: no case. Counted, and nothing follows.
    premises = [("set:f", mul("f", sub("f", 1))), ("set:g", mul("g", sub("g", 1))),
                ("three", sub(add("f", "g"), 3))]
    s = solver(["f", "g"], premises)
    assert isinstance(s.implies(mul("f", "g")), Unknown)
    assert s.query_split_unsat == 1


def test_over_the_cap():
    # 13 flags tied by one premise: 2^13 cases, over CASE_SPLIT_GROUP_CAP.
    fs = [f"b{i}" for i in range(13)]
    premises = [(f"set:{f}", mul(f, sub(f, 1))) for f in fs]
    premises.append(("sum", sub(add(*fs), 1)))
    s = solver(fs, premises)
    assert isinstance(s.implies(mul(*fs[:2])), Unknown)
    assert s.query_split_capped == 1


def test_switch():
    s = alignment(query_split=False)
    assert isinstance(s.implies(PRODUCTS), Unknown)
    assert s.query_splits == 0


@pytest.mark.parametrize("seed", range(100))
def test_exact_on_a_small_field(seed):
    # Over F_101: x, y, z with sets of 2 or 3 values, random premises over
    # them (a solution planted), and a query that is often 0 on every
    # solution. QC proves the query exactly when it is 0 on every solution:
    # sound, and complete here since every premise is over these variables.
    p = 101
    rng = random.Random(seed)
    names = ["x", "y", "z"]
    sets = {x: sorted(rng.sample(range(p), rng.choice([2, 3]))) for x in names}
    point = {x: rng.choice(v) for x, v in sets.items()}

    def rand_poly():
        terms = {}
        for _ in range(rng.randint(1, 3)):
            vs = rng.sample(names, rng.randint(1, 2))
            m = tuple(sorted((x, rng.randint(1, 2)) for x in vs))
            terms[m] = rng.randrange(1, p)
        return terms

    def value(poly, a):
        return sum(c * _mono(m, a, p) for m, c in poly.items()) % p

    premises = []
    for _ in range(rng.randint(1, 2)):
        t = rand_poly()
        t[()] = (t.get((), 0) - value(t, point)) % p  # the point is a solution
        premises.append(t)
    # The query: a premise times something, plus noise now and then.
    q = _times(rand_poly(), rng.choice(premises), p)
    if rng.random() < 0.4:
        noise = rand_poly()
        for m, c in noise.items():
            q[m] = (q.get(m, 0) + c) % p
    expr = lambda poly: add(*(mul(c, *[x for x, e in m for _ in range(e)]) if m else c
                              for m, c in poly.items())) if poly else 0  # noqa: E731
    sets_as_premises = [(f"set:{x}", mul(*(sub(x, v) for v in vals))) for x, vals in sets.items()]
    s = solver(names, sets_as_premises + [(f"p{i}", expr(t)) for i, t in enumerate(premises)], p=p)
    sols = [dict(zip(names, a)) for a in itertools.product(*sets.values())
            if all(value(t, dict(zip(names, a))) == 0 for t in premises)]
    holds = all(value(q, a) == 0 for a in sols)
    got = s.implies(expr(q))
    assert isinstance(got, Implied) == holds, (q, sols, got)


def _mono(m, a, p):
    out = 1
    for x, e in m:
        out = out * pow(a[x], e, p) % p
    return out


def _times(a, b, p):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            exps = {}
            for x, e in ma + mb:
                exps[x] = exps.get(x, 0) + e
            m = tuple(sorted(exps.items()))
            out[m] = (out.get(m, 0) + ca * cb) % p
    return {m: c for m, c in out.items() if c}
