"""Constant-coefficient entailment, its certificates, and bounded declines."""

import random
from itertools import product

from src.polysolver import Implied, PolySolver, Unknown, VarTable
from src.polysolver import poly as P
from src.polysolver.linear import Limits, Span, verify


def sub(a, b):
    return [a, "-", b]


def add(a, b):
    return [a, "+", b]


def mul(a, b):
    return [a, "*", b]


def solver(premises, **kwargs):
    names = {"x", "y", "z", "a", "b", "f"}
    s = PolySolver(VarTable(), names, **kwargs)
    for i, premise in enumerate(premises):
        s.add_premise(premise, f"p{i}")
    return s


def test_linear_combination_and_exact_provenance():
    s = solver([sub("x", "y"), sub("y", "z"), sub("a", "b")])
    verdict = s.implies(sub("x", "z"))
    assert verdict.rule == "linear-combination"
    assert verdict.premises == ("p0", "p1")
    assert verdict.solved == verdict.ranges == ()
    assert isinstance(s.implies(sub("x", "a")), Unknown)


def test_nonlinear_monomials_are_coordinates_not_multipliers():
    s = solver([mul("f", "a"), mul("f", "b")])
    verdict = s.implies(mul("f", add("a", "b")))
    assert verdict.rule == "linear-combination"
    assert verdict.premises == ("p0", "p1")
    # x = y implies f*x = f*y, but that needs multiplying a premise by f,
    # which this rule intentionally does not do.
    t = solver([sub("x", "y")])
    verdict = t.implies(mul("f", sub("x", "y")))
    assert verdict.rule == "polynomial-multiple"
    assert t.linear_combinations == 0  # the span rule did not multiply a row


def test_higher_degree_terms_may_cancel():
    s = solver([sub(mul("x", "x"), "y"), sub(mul("x", "x"), "z")])
    assert s.implies(sub("y", "z")).rule == "linear-combination"


def test_checked_equation_can_use_the_span():
    s = solver([sub("x", add("a", 1)), sub("y", mul(2, "x"))])
    verdict = s.add_solved("y", add(mul(2, "a"), 2), "h:y")
    assert verdict.rule == "linear-combination"
    assert s.implies(sub("y", add(mul(2, "a"), 2))).rule == "trivial"


def test_growth_and_substitutions_invalidate_span_caches():
    s = solver([sub("x", "y")])
    assert isinstance(s.implies(sub("x", "z")), Unknown)
    s.add_premise(sub("y", "z"), "later")
    assert s.implies(sub("x", "z")).rule == "linear-combination"
    assert s.add_solved("y", "z", "h:y").rule == "normalize"
    verdict = s.implies(sub("x", "z"))
    assert isinstance(verdict, Implied)
    assert verdict.premises == ("p0", "later")  # cached original proof stays valid
    # Rewriting a factor can create combinations that were absent before.
    t = solver(
        [sub(mul("x", "z"), mul("y", "z")), sub(mul("y", "z"), "b"), sub("x", "a")]
    )
    target = sub(mul("a", "z"), "b")
    assert isinstance(t.implies(target), Unknown)
    assert t.add_solved("x", "a", "h:x").rule == "normalize"
    verdict = t.implies(target)
    assert verdict.rule == "linear-combination" and "h:x" in verdict.solved


def test_completed_components_can_be_combined_for_a_query():
    s = solver([sub("x", "y"), sub("a", "b")])
    assert isinstance(s.implies("x"), Unknown)
    assert isinstance(s.implies("a"), Unknown)
    verdict = s.implies(add(sub("x", "y"), sub("a", "b")))
    assert verdict.rule == "linear-combination"


def test_rule_can_be_disabled_for_ablation_and_nonzero_constant_policy():
    s = solver([sub("x", "y"), sub("y", "z")], linear_combinations=False)
    assert isinstance(s.implies(sub("x", "z")), Unknown)
    contradictory = solver([sub("x", "y"), sub("x", add("y", 1))])
    assert isinstance(contradictory.implies(1), Unknown)


def test_span_certificate_reconstructs_original_rows():
    p = 17
    x, y, z = (P.var_poly(v) for v in range(3))
    rows = {10: P.add(x, y, p, -2), 20: P.add(y, z, p, -3)}
    target = P.add(P.scale(x, 5, p), z, p, -30)
    span = Span(p)
    for i, row in rows.items():
        assert span.add(i, row)
    certificate = span.solve(target)
    assert certificate == ((10, 5), (20, 10))
    assert verify(target, certificate, rows, p)
    assert not verify(target, ((10, 4), (20, 10)), rows, p)
    assert not verify(target, ((999, 1),), rows, p)


def test_budget_limits_preserve_existing_proofs():
    p = 17
    x, y = P.var_poly(0), P.var_poly(1)
    span = Span(p, Limits(rows=1, terms=4, operations=10))
    assert span.add(0, x)
    assert not span.add(1, y) and span.capped
    assert span.solve(x) == ((0, 1),)
    assert span.solve(y) is None
    empty = Span(p, Limits(rows=1, terms=0, operations=0))
    assert not empty.add(0, x) and empty.solve(x) is None
    operations = Span(p, Limits(rows=4, terms=100, operations=0))
    assert operations.add(0, P.add(x, y, p))
    assert not operations.add(1, x)
    assert operations.solve(y) is None


def test_small_field_exhaustive_soundness_of_span_verdicts():
    p = 7
    rng = random.Random(23194)
    monomials = [(), ((0, 1),), ((1, 1),), ((0, 2),), ((0, 1), (1, 1))]

    def evaluate(row, values):
        return sum(c * product_value(m, values) for m, c in row.items()) % p

    def product_value(m, values):
        result = 1
        for v, exponent in m:
            result *= values[v] ** exponent
        return result

    for _ in range(40):
        rows = {
            i: {m: c for m in monomials if (c := rng.randrange(p))} for i in range(3)
        }
        span = Span(p)
        for i, row in rows.items():
            span.add(i, row)
        models = [
            values
            for values in product(range(p), repeat=2)
            if all(evaluate(row, values) == 0 for row in rows.values())
        ]
        for _ in range(15):
            coefficients = [rng.randrange(p) for _ in rows]
            target = {}
            for i, c in enumerate(coefficients):
                target = P.add(target, rows[i], p, c)
            certificate = span.solve(target)
            assert certificate is not None and verify(target, certificate, rows, p)
            assert all(evaluate(target, values) == 0 for values in models)
        # Arbitrary queries may decline. Any returned proof still reconstructs
        # q exactly and holds on every finite-field model of the premises.
        for _ in range(10):
            target = {m: c for m in monomials if (c := rng.randrange(p))}
            certificate = span.solve(target)
            if certificate is not None:
                assert verify(target, certificate, rows, p)
                assert all(evaluate(target, values) == 0 for values in models)
