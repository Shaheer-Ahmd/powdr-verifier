"""Rule Q (a quotient split into d != 0 and d = 0) and rule S' (no-wrap pins)."""
from functools import reduce

import pytest

from src.polysolver import BABYBEAR, Implied, PolySolver, Quotient, Unknown, VarTable

P = BABYBEAR


def add(*es):
    return reduce(lambda a, b: [a, "+", b], es)


def mul(*es):
    return reduce(lambda a, b: [a, "*", b], es)


def sub(a, b):
    return [a, "-", b]


def gadget(ranges=True, **kw):
    """The is-zero gadget: c = a0*m0 + a1*m1, c boolean, (1 - c)*ai = 0; ai bytes."""
    s = PolySolver(VarTable(), declared={"a0", "a1", "m0", "m1", "c"}, **kw)
    s.add_premise(sub(add(mul("a0", "m0"), mul("a1", "m1")), "c"), tag="sum")
    s.add_premise(mul("c", sub("c", 1)), tag="bool")
    for a in ("a0", "a1"):
        s.add_premise(mul(sub(1, "c"), a), tag=f"off:{a}")
        if ranges:
            s.add_range(a, 0, 255, tag=f"byte:{a}")
    s.propagate()
    return s


S = add("a0", "a1")


def test_inverse_of_sum_is_implied():
    # f := c / (a0 + a1) or 0. d != 0: S*(c/S) - c = 0. d = 0: both bytes are 0, so c = 0.
    s = gadget()
    defs = s.make_defs({"f": Quotient("c", S)})
    v = s.implies(sub(mul(S, "f"), "c"), defs)
    assert isinstance(v, Implied) and v.rule == "quotient-split"
    assert "assume f's denominator = 0" in v.premises
    assert {"byte:a0", "byte:a1", "sum"} <= set(v.solved)


def test_without_ranges_the_zero_branch_fails():
    # a0 = 1, a1 = p - 1 makes S = 0 with c = 1: the claim is false without byte ranges.
    s = gadget(ranges=False)
    defs = s.make_defs({"f": Quotient("c", S)})
    v = s.implies(sub(mul(S, "f"), "c"), defs)
    assert isinstance(v, Unknown) and "denominator = 0" in v.note


def test_wrong_claim_fails_the_nonzero_branch():
    s = gadget()
    defs = s.make_defs({"f": Quotient("c", S)})
    v = s.implies(sub(mul(S, "f"), 1), defs)  # S*f = 1 needs c = 1 where S != 0
    assert isinstance(v, Unknown) and "denominator != 0" in v.note


def test_not_linear_in_the_quotient():
    s = gadget()
    defs = s.make_defs({"f": Quotient("c", S)})
    v = s.implies(sub(mul(S, "f", "f"), "c"), defs)
    assert isinstance(v, Unknown) and "not linear" in v.note


def test_fork_leaves_the_parent_alone():
    # The fork assumes S = 0; the parent must not learn a0 = 0 from it.
    s = gadget()
    defs = s.make_defs({"f": Quotient("c", S)})
    assert isinstance(s.implies(sub(mul(S, "f"), "c"), defs), Implied)
    assert isinstance(s.implies("a0"), Unknown)


@pytest.mark.parametrize("on", [True, False])
def test_s_prime_pins_a_no_wrap_sum(on):
    s = PolySolver(VarTable(), declared={"a", "b", "x"}, nowrap_pins=on)
    s.add_premise(add("a", mul(2, "b")), tag="p")  # a + 2b = 0, a and b bytes
    s.add_premise(sub("x", mul("a", "b")), tag="q")
    s.add_range("a", 0, 255, tag="ra")
    s.add_range("b", 0, 255, tag="rb")
    s.propagate()
    assert isinstance(s.implies("x"), Implied) == on  # x = a*b = 0 once both are pinned


def test_s_prime_needs_no_wrap_and_no_constant():
    s = PolySolver(VarTable(), declared={"a", "b", "c", "d"})
    s.add_premise(add("a", mul(P - 1, "b")), tag="p")  # a - b: may wrap (a = b)
    s.add_premise(add("c", "d", -3), tag="q")  # c + d = 3: not a zero sum
    for v in "abcd":
        s.add_range(v, 0, 255, tag=f"r{v}")
    s.propagate()
    assert all(isinstance(s.implies(v), Unknown) for v in "abcd")
