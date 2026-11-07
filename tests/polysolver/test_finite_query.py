"""Finite parameters may prove identities without fixing any parameter."""

import itertools
import random

from src.polysolver import Implied, PolySolver, Unknown, VarTable, poly
from src.polysolver.finite_query import finite_fits, identity_on_fits, reduce_parameters


def solver(p=101):
    return PolySolver(
        VarTable(),
        ["a", "b", "x", "y"],
        p=p,
        max_terms=p - 1,
        constants=False,
        one_hot=True,
        case_split=False,
        linear_combinations=False,
    )


def test_boolean_parameter_identity_leaves_data_symbolic():
    s = solver()
    s.add_premise(["a", "*", ["a", "-", 1]], "a-bit")
    q = [["a", "*", "a"], "*", "x"]
    proof = s.implies([q, "-", ["a", "*", "x"]])
    # This can also be seen as a polynomial multiple, so test F directly.
    k = poly.zkey(poly.expand([q, "-", ["a", "*", "x"]], s._plain, s.p), s.p)
    proof = s._rule_f(k)
    assert isinstance(proof, Implied) and proof.rule == "finite-identity"
    assert "a-bit" in proof.premises
    assert not s._solved


def test_relation_true_in_multiple_fits_without_fixed_parameters():
    s = solver()
    for x in ("a", "b"):
        s.add_premise([x, "*", [x, "-", 1]], x + "-bit")
    s.add_premise([["a", "+", "b"], "-", 1], "one")
    q = [[["a", "*", "b"], "*", "x"], "+", [["a", "*", "b"], "*", "y"]]
    proof = s.implies(q)
    assert isinstance(proof, Implied) and proof.rule == "finite-identity"
    assert {"a-bit", "b-bit", "one"} <= set(proof.premises)
    assert not s._solved


def test_nonzero_parameter_fit_is_unknown_even_when_data_has_range():
    s = solver()
    s.add_premise(["a", "*", ["a", "-", 1]], "bit")
    s.add_range("x", 0, 1, "x-small")
    assert isinstance(s.implies(["a", "*", "x"]), Unknown)


def test_unsatisfiable_finite_fragment_is_unused():
    s = solver()
    for x in ("a", "b"):
        s.add_premise([x, "*", [x, "-", 1]], x + "-bit")
    s.add_premise([["a", "+", "b"], "-", 3], "no-fit")
    assert isinstance(s.implies(["a", "*", "x"]), Unknown)


def test_cap_cannot_turn_partial_enumeration_into_proof():
    d = {0: [0, 1], 1: [0, 1]}
    f = finite_fits([], d, 7, max_cases=3)
    assert f.capped and not identity_on_fits({}, f, 7)


def test_cache_tracks_domain_changes_and_new_premises():
    s = solver()
    for x in ("a", "b"):
        s.add_premise([x, "*", [x, "-", 1]], x + "-bit")
    assert isinstance(s.implies(["a", "*", "b"]), Unknown)
    s.add_premise([["a", "+", "b"], "-", 1], "one")
    assert isinstance(s.implies(["a", "*", "b"]), Implied)


def test_reduction_matches_all_small_field_evaluations():
    rng = random.Random(707)
    for _ in range(150):
        p = rng.choice([5, 7, 11])
        q = {}
        for _ in range(6):
            m = tuple((v, e) for v in range(3) if (e := rng.randrange(3)))
            c = rng.randrange(p)
            q[m] = c
        q = {m: c for m, c in q.items() if c}
        parameter = {0: rng.randrange(p)}
        reduced = reduce_parameters(q, parameter, p)
        for b, c in itertools.product(range(p), repeat=2):
            full = {**parameter, 1: b, 2: c}
            assert reduce_parameters(q, full, p) == reduce_parameters(reduced, full, p)


def test_finite_identity_sound_over_exhaustive_models():
    rng = random.Random(1107)
    for _ in range(150):
        p = rng.choice([5, 7])
        domains = {
            0: rng.sample(range(p), rng.randint(1, 3)),
            1: rng.sample(range(p), rng.randint(1, 3)),
        }
        premise = {((0, 1),): 1, ((1, 1),): rng.randrange(1, p), (): rng.randrange(p)}
        q = {
            ((0, 1), (2, 1)): rng.randrange(1, p),
            ((1, 1), (2, 1)): rng.randrange(1, p),
            ((2, 1),): rng.randrange(p),
        }
        fits = finite_fits([premise], domains, p)
        if identity_on_fits(q, fits, p):
            for a, b, x in itertools.product(domains[0], domains[1], range(p)):
                env = {0: a, 1: b, 2: x}
                if not reduce_parameters(premise, env, p):
                    assert not reduce_parameters(q, env, p)
