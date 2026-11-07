"""Total-quotient branches and nonlinear no-wrap, including field countermodels."""

import copy
from itertools import product

import pytest

from src.polysolver import (
    Implied,
    InvalidDefs,
    PolySolver,
    Unknown,
    UnsupportedExpr,
    VarTable,
)
from src.polysolver.defs import Opaque, Quotient
from src.polysolver.quotient import nowrap_parts


def _solver(names, *, p=2013265921, max_terms=4096):
    return PolySolver(VarTable(), declared=names, p=p, max_terms=min(max_terms, p - 1))


def _quotient_query(n, d):
    return [["f", "*", d], "-", n]


def test_total_quotient_at_zero_and_nonzero_constants():
    s = _solver(())
    assert isinstance(s.implies("f", s.make_defs({"f": Quotient(5, 0)})), Implied)
    assert isinstance(
        s.implies(["f", "-", 3], s.make_defs({"f": Quotient(6, 2)})), Implied
    )
    assert isinstance(s.implies("f", s.make_defs({"f": Quotient(6, 2)})), Unknown)
    assert isinstance(
        s.implies(_quotient_query(5, 0), s.make_defs({"f": Quotient(5, 0)})), Unknown
    )


def test_linear_sum_zero_branch_uses_bounded_terms_and_provenance():
    s = _solver(("x", "y", "n", "i", "j"))
    s.add_range("x", 0, 255, "byte-x")
    s.add_range("y", 0, 255, "byte-y")
    s.add_premise([[["x", "*", "i"], "+", ["y", "*", "j"]], "-", "n"], "gadget")
    d = ["x", "+", "y"]
    v = s.implies(_quotient_query("n", d), s.make_defs({"f": Quotient("n", d)}))
    assert isinstance(v, Implied) and v.rule == "quotient-split"
    assert {"byte-x", "byte-y", "gadget"} <= set(v.premises + v.solved)
    assert set(v.ranges) == {"x", "y"}
    assert not any(tag.startswith("Q local") for tag in v.premises + v.solved)


def test_squared_differences_use_radical_before_substitution():
    s = _solver(("x", "y", "a", "b", "n", "i", "j"))
    for name in ("x", "y", "a", "b"):
        s.add_range(name, 0, 255, f"byte-{name}")
    xa, yb = ["x", "-", "a"], ["y", "-", "b"]
    d = [[xa, "*", xa], "+", [yb, "*", yb]]
    s.add_premise([[[xa, "*", "i"], "+", [yb, "*", "j"]], "-", "n"], "gadget")
    v = s.implies(_quotient_query("n", d), s.make_defs({"f": Quotient("n", d)}))
    assert isinstance(v, Implied)
    assert set(v.ranges) == {"x", "y", "a", "b"}


@pytest.mark.parametrize("with_ranges", [False, True])
def test_undischarged_zero_denominator_branch_stays_unknown(with_ranges):
    s = _solver(("x", "y", "n"))
    if with_ranges:
        s.add_range("x", 0, 1, "x-range")
        s.add_range("y", 0, 1, "y-range")
    d = ["x", "+", "y"]
    # n is independent, so d=0 does not imply n=0.
    assert isinstance(
        s.implies(_quotient_query("n", d), s.make_defs({"f": Quotient("n", d)})),
        Unknown,
    )


def test_no_wrap_boundary_prevents_false_sum_of_squares_proof():
    s = _solver(("x", "y", "n"), p=17)
    s.add_range("x", 0, 4, "x-range")
    s.add_range("y", 0, 4, "y-range")
    d = [["x", "*", "x"], "+", ["y", "*", "y"]]
    s.add_premise(["n", "-", "x"], "n-is-x")
    assert nowrap_parts(s, d)[0] == []
    # Countermodel: x=1, y=4, d=17=0, n=1, f=0, q=-1.
    assert isinstance(
        s.implies(_quotient_query("n", d), s.make_defs({"f": Quotient("n", d)})),
        Unknown,
    )


def test_opposite_signed_squares_do_not_split():
    s = _solver(("x", "y", "n"))
    s.add_range("x", 0, 4, "x-range")
    s.add_range("y", 0, 4, "y-range")
    d = [["x", "*", "x"], "-", ["y", "*", "y"]]
    s.add_premise(["n", "-", "x"], "n-is-x")
    assert nowrap_parts(s, d)[0] == []
    assert isinstance(
        s.implies(_quotient_query("n", d), s.make_defs({"f": Quotient("n", d)})),
        Unknown,
    )


def test_false_numerator_and_nonlinear_or_several_quotients_decline():
    s = _solver(("x",))
    defs = s.make_defs({"f": Quotient(1, "x"), "g": Quotient(2, "x")})
    assert isinstance(s.implies([["f", "*", "x"], "+", 1], defs), Unknown)
    assert isinstance(s.implies(["f", "*", "f"], defs), Unknown)
    assert isinstance(s.implies(["f", "+", "g"], defs), Unknown)


def test_local_assumption_and_pins_do_not_leak_to_outer_solver():
    s = _solver(("x", "y", "n", "i", "j"))
    for name in ("x", "y"):
        s.add_range(name, 0, 255, f"byte-{name}")
    s.add_premise([[["x", "*", "i"], "+", ["y", "*", "j"]], "-", "n"], "gadget")
    s.propagate()
    assert isinstance(s.implies("n"), Unknown)
    state = copy.deepcopy((s._domains, s._solved, s._solved_tag))
    count = len(s._premises)
    d = ["x", "+", "y"]
    assert isinstance(
        s.implies(_quotient_query("n", d), s.make_defs({"f": Quotient("n", d)})),
        Implied,
    )
    assert len(s._premises) == count
    assert state == (s._domains, s._solved, s._solved_tag)
    assert isinstance(s.implies("n"), Unknown)


def test_quotients_preserve_definition_validation_and_opacity_elsewhere():
    s = _solver(("x",))
    with pytest.raises(InvalidDefs, match="D1"):
        s.make_defs({"x": Quotient(1, "x")})
    with pytest.raises(InvalidDefs, match="D2"):
        s.make_defs({"f": Quotient("missing", "x")})
    with pytest.raises(InvalidDefs, match="D2"):
        s.make_defs({"f": Quotient(1, "g"), "g": 1})
    with pytest.raises(UnsupportedExpr):
        s.make_defs({"f": Quotient(Quotient(1, "x"), "x")})
    defs = s.make_defs({"f": Quotient(1, "x")})
    assert s.normal_form("f", defs) is None
    assert isinstance(
        s.implies("f", s.make_defs({"f": Opaque({"QuotientOrZero": [1, "x"]})})),
        Unknown,
    )


def test_small_prime_bounded_squared_queries_agree_with_exhaustive_models():
    # A small finite-field oracle is enough to catch equality at the wrap
    # boundary and sign errors in both branches without an SMT dependency.
    p = 17
    for hi, ncoeff in product((1, 2, 3, 4), (0, 1, 3)):
        s = _solver(("x", "y", "n"), p=p)
        s.add_range("x", 0, hi, "rx")
        s.add_range("y", 0, hi, "ry")
        n = [ncoeff, "*", "x"]
        s.add_premise(["n", "-", n], "n-definition")
        d = [["x", "*", "x"], "+", ["y", "*", "y"]]
        result = s.implies(
            _quotient_query("n", d), s.make_defs({"f": Quotient("n", d)})
        )
        true_for_every_model = all(
            (x * x + y * y) % p != 0 or ncoeff * x % p == 0
            for x, y in product(range(hi + 1), repeat=2)
        )
        if isinstance(result, Implied):
            assert true_for_every_model, (hi, ncoeff)
