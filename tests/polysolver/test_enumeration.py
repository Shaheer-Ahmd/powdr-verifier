"""fixed_values, find_case and all_cases against a plain enumeration of every assignment."""
import itertools
import random

import pytest

from src.polysolver.enumeration import (
    AllPass,
    Found,
    Fixed,
    GaveUp,
    NoSolution,
    Solutions,
    all_cases,
    find_case,
    fixed_values,
)

P = 2013265921  # BabyBear
HALF = (P + 1) // 2  # 1/2 in F_p
CAP = 100_000


def value(q, a):
    """q at the assignment a (a dict)."""
    total = 0
    for m, c in q:
        for x, e in m:
            c = c * pow(a[x], e, P) % P
        total += c
    return total % P


def lin(c0=0, **w):
    """c0 + sum w_x * x, as (monomial, coeff) pairs."""
    terms = [(((x, 1),), c % P) for x, c in w.items()]
    return tuple(terms + ([((), c0 % P)] if c0 % P else []))


def brute(polys, domains):
    """What fixed_values should say, from every assignment."""
    names = list(domains)
    sols = [
        dict(zip(names, vs))
        for vs in itertools.product(*domains.values())
        if all(value(q, dict(zip(names, vs))) == 0 for q in polys)
    ]
    if not sols:
        return NoSolution
    return {x: sols[0][x] for x in names if all(s[x] == sols[0][x] for s in sols)}


def random_instance(rng):
    """2 to 5 variables with three values each, and 1 to 3 small polynomials.

    Most instances have a solution planted: each polynomial's constant is
    chosen so that one assignment is a zero.
    """
    names = [f"x{i}" for i in range(rng.randint(2, 5))]
    pool = [(0, 1, 2), (0, HALF, 1), (0, 1, P - 1)]
    domains = {
        x: rng.choice(pool) if rng.random() < 0.7 else tuple(rng.sample(range(8), 3))
        for x in names
    }
    planted = {x: rng.choice(domains[x]) for x in names}
    polys = []
    for _ in range(rng.randint(1, 3)):
        terms = {}
        for _ in range(rng.randint(1, 3)):
            vs = rng.sample(names, rng.randint(1, 2))
            m = tuple(sorted((x, rng.randint(1, 2)) for x in vs))
            terms[m] = rng.choice([1, 2, 3, P - 1, P - 2])
        if rng.random() < 0.8:
            c = -value(terms.items(), planted) % P
        else:
            c = rng.randint(0, 4)
        if c:
            terms[()] = (terms.get((), 0) + c) % P
        polys.append(tuple(terms.items()))
    return polys, domains


def test_random_instances_match_a_full_enumeration():
    rng = random.Random(20261101)
    seen = {"fixed": 0, "none": 0, "some": 0}
    for _ in range(400):
        polys, domains = random_instance(rng)
        want = brute(polys, domains)
        got = fixed_values(polys, domains, P, CAP)
        if want is NoSolution:
            assert isinstance(got, NoSolution)
            seen["none"] += 1
            continue
        assert isinstance(got, Fixed) and got.values == want
        seen["fixed" if len(want) == len(domains) else "some"] += 1
        # The answer is a property of the solutions, not of the search order.
        names = list(domains)
        rng.shuffle(names)
        shuffled = {x: domains[x] for x in names}
        again = fixed_values(rng.sample(polys, len(polys)), shuffled, P, CAP)
        assert again.values == got.values
    # Each outcome occurs: a unique solution, none, and some fixed but not all.
    assert all(n > 20 for n in seen.values()), seen


def test_any_three_values():
    # a = b and a + b = 1: only a = b = 1/2, which {0, 1, 2} does not have.
    polys = [lin(a=1, b=-1), lin(-1, a=1, b=1)]
    assert isinstance(fixed_values(polys, {"a": (0, 1, 2), "b": (0, 1, 2)}, P, CAP), NoSolution)
    got = fixed_values(polys, {"a": (0, HALF, 1), "b": (0, HALF, 1)}, P, CAP)
    assert got == Fixed({"a": HALF, "b": HALF}, got.nodes)


def test_constants_and_missing_domains():
    assert isinstance(fixed_values([lin(5)], {"a": (0, 1, 2)}, P, CAP), NoSolution)
    assert fixed_values([lin()], {}, P, CAP).values == {}  # the zero polynomial holds
    assert fixed_values([], {"a": (3,)}, P, CAP).values == {"a": 3}  # free, one value
    with pytest.raises(ValueError):
        fixed_values([lin(a=1)], {}, P, CAP)


def test_gave_up_keeps_what_it_proved():
    # a = 2 and c = 1; b and d are free. The order is a, c, b, d. Two fits take
    # 8 values, proving a takes 2 more, and c needs more than the budget of 10.
    polys = [lin(-2, a=1), lin(-1, c=1)]
    domains = {x: (0, 1, 2) for x in "abcd"}
    assert fixed_values(polys, domains, P, CAP).values == {"a": 2, "c": 1}
    got = fixed_values(polys, domains, P, 10)
    assert isinstance(got, GaveUp) and got.values == {"a": 2}


# ------------------------------------------------------------ find_case


def solutions(polys, domains):
    names = list(domains)
    return [
        dict(zip(names, vs))
        for vs in itertools.product(*domains.values())
        if all(value(q, dict(zip(names, vs))) == 0 for q in polys)
    ]


def test_find_case_matches_a_full_enumeration():
    # bad(a): a random polynomial t is nonzero at a. find_case finds a
    # solution with t != 0 exactly when the enumeration has one.
    rng = random.Random(20261123)
    seen = {"found": 0, "all pass": 0, "none": 0}
    for _ in range(400):
        polys, domains = random_instance(rng)
        t, _ = random_instance(rng)
        t = t[0]
        names = list(domains)
        t = tuple((m, c) for m, c in t if all(x in names for x, _ in m))  # over these variables

        calls = []

        def bad(a):
            calls.append(a)
            return value(t, a) != 0

        sols = solutions(polys, domains)
        got = find_case(polys, domains, P, CAP, bad)
        if not sols:
            assert isinstance(got, NoSolution)
            seen["none"] += 1
        elif any(value(t, a) != 0 for a in sols):
            assert isinstance(got, Found) and got.case in sols and value(t, got.case) != 0
            assert calls[-1] == got.case  # it stops at the first bad one
            seen["found"] += 1
        else:
            assert isinstance(got, AllPass) and got.solutions == len(sols) == len(calls)
            seen["all pass"] += 1
    assert all(n > 20 for n in seen.values()), seen


def test_find_case_gives_up_over_the_budget():
    domains = {f"x{i}": (0, 1, 2) for i in range(8)}
    got = find_case([lin(x0=1, x1=-1)], domains, P, 50, lambda a: False)
    assert isinstance(got, GaveUp)


def test_find_case_with_a_constant():
    # A nonzero constant polynomial has no solution; a zero one holds everywhere.
    assert isinstance(find_case([lin(3)], {"a": (0, 1)}, P, CAP, lambda a: True), NoSolution)
    got = find_case([()], {"a": (0, 1)}, P, CAP, lambda a: False)
    assert isinstance(got, AllPass) and got.solutions == 2


def test_all_cases_is_the_full_enumeration():
    # Every solution once, in any order, and as many values tried as find_case
    # tries when no case is bad.
    rng = random.Random(20261205)
    for _ in range(300):
        polys, domains = random_instance(rng)
        got = all_cases(polys, domains, P, CAP)
        assert isinstance(got, Solutions)
        key = sorted(domains)
        want = sorted(tuple(a[x] for x in key) for a in solutions(polys, domains))
        assert sorted(tuple(a[x] for x in key) for a in got.cases) == want
        passed = find_case(polys, domains, P, CAP, lambda a: False)
        assert got.nodes == passed.nodes


def test_all_cases_gives_up_over_the_budget_and_has_none_for_a_constant():
    domains = {f"x{i}": (0, 1, 2) for i in range(8)}
    assert isinstance(all_cases([lin(x0=1, x1=-1)], domains, P, 50), GaveUp)
    assert all_cases([lin(3)], {"a": (0, 1)}, P, CAP).cases == []
