"""Exact source-root cases, including exhaustive small-field soundness oracles."""

import itertools
import random

from src.polysolver import Implied, PolySolver, VarTable
from src.polysolver.root_cases import bounded_root_cases


def mul(a, b):
    return [a, "*", b]


def sub(a, b):
    return [a, "-", b]


def solver():
    s = PolySolver(
        VarTable(),
        ["x", "b", "y"],
        p=101,
        max_terms=100,
        constants=False,
        one_hot=False,
        case_split=False,
        linear_combinations=False,
    )
    s.add_range("b", 0, 1, "bit-bounds")
    s.add_premise(mul("b", sub("b", 1)), "bit-roots")
    # Tests call propagate explicitly so one_hot can expose the proved finite
    # parameter domain without guessing that an integer interval is finite.
    s._narrow_domain(s.table.var("b"), 0, 1, ["bit-roots"], frozenset({0, 1}))
    return s


def key(s, q):
    return tuple(sorted(dict(s.normal_form(q)).items()))


def test_exact_roots_filter_a_wide_range_without_enumerating_it():
    s = solver()
    s.add_range("x", 0, 20, "x-bounds")
    form = [mul(2, "x"), "+", "b"]
    s.add_premise(mul(sub(form, 8), sub(form, 9)), "definition")
    q = sub("x", 4)
    proof = bounded_root_cases(s, key(s, q))
    assert proof and proof.parameter_fits == 2 and proof.feasible_roots == 2
    verdict = s.implies(q)
    assert isinstance(verdict, Implied)
    assert verdict.rule == "bounded-root-cases"
    assert {"definition", "x-bounds", "bit-roots"} <= set(verdict.premises)


def test_zero_factor_parameter_case_does_not_constrain_data():
    s = solver()
    s.add_range("x", 0, 20, "x-bounds")
    s.add_premise(mul("b", sub("x", 4)), "conditional")
    assert bounded_root_cases(s, key(s, sub("x", 4))) is None


def test_caps_and_two_data_variables_decline():
    s = solver()
    s.add_range("x", 0, 20, "x-bounds")
    form = [mul(2, "x"), "+", "b"]
    s.add_premise(mul(sub(form, 8), sub(form, 9)), "definition")
    assert bounded_root_cases(s, key(s, sub("x", 4)), max_cases=1) is None
    assert bounded_root_cases(s, key(s, sub("x", 4)), max_premises=0) is None
    t = solver()
    t.add_range("x", 0, 20, "x-bounds")
    t.add_premise(mul(sub("x", "y"), sub("x", 4)), "two-data")
    assert bounded_root_cases(t, key(t, sub("x", 4))) is None


def test_all_empty_root_cases_decline():
    s = solver()
    s.add_range("x", 0, 1, "x-bounds")
    s.add_premise(mul(sub("x", 4), sub("x", 5)), "impossible")
    assert bounded_root_cases(s, key(s, sub("x", 4))) is None


def test_random_small_field_proofs_agree_with_exhaustive_models():
    rng = random.Random(741)
    proofs = 0
    for _ in range(100):
        s = solver()
        lo = rng.randrange(20)
        hi = lo + rng.randrange(1, 35)
        s.add_range("x", lo, hi, "x-bounds")
        a, c = rng.randrange(1, 101), rng.randrange(101)
        roots = (rng.randrange(101), rng.randrange(101))
        form = [mul(a, "x"), "+", mul(c, "b")]
        premise = mul(sub(form, roots[0]), sub(form, roots[1]))
        s.add_premise(premise, "definition")
        models = [
            (x, b)
            for x, b in itertools.product(range(lo, hi + 1), (0, 1))
            if ((a * x + c * b - roots[0]) * (a * x + c * b - roots[1])) % 101 == 0
        ]
        targets = {x for x, _ in models} | {rng.randrange(101)}
        for target in targets:
            q = sub("x", target)
            if bounded_root_cases(s, key(s, q)):
                proofs += 1
                assert models and all(x == target for x, _ in models)
    assert proofs >= 5
