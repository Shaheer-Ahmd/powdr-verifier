"""Gated ranges (add_gated_range) and rule GR, which opens one once its gate is known nonzero."""

import pytest

from src.polysolver import Cond, Implied, PolySolver, UndefinedVariable, Unknown, VarTable

from .test_spec import mul, sub


def solver(*names, **kw):
    return PolySolver(VarTable(), declared=list(names), **kw)


def gated(**kw):
    """m != 0 => v - 1 in [0, 255], with m a 0/1 gate and nothing yet about m's value."""
    s = solver("m", "v", **kw)
    s.add_premise(mul("m", sub("m", 1)), "bool:m")
    s.add_gated_range("m", sub("v", 1), 0, 255, "g")
    s.propagate()
    return s


def test_closed_while_the_gate_is_open_to_zero():
    s = gated()
    assert s.interval("v") is None
    assert (s.gated_ranges, s.gated_ranges_opened) == (1, 0)


def test_opens_once_the_gate_is_proved_one():
    s = gated()
    s.add_premise(sub("m", 1), "on")
    s.propagate()
    # The fresh name r = v - 1 gets [0, 255]; IB's open end gives v.
    assert s.interval("v")[:2] == (1, 256)
    assert s.gated_ranges_opened == 1
    tags = s._domains[s._var("#gated:g")].tags
    assert "g" in tags and "on" in tags


def test_opens_by_a_premise_over_other_variables():
    """The gate m0 + m1 is proved 1 only once c = 1 rewrites c * (1 - m0 - m1)."""
    s = solver("c", "m0", "m1", "v")
    for x in ("m0", "m1"):
        s.add_premise(mul(x, sub(x, 1)), f"bool:{x}")
    s.add_premise(mul("c", sub(sub(1, "m0"), "m1")), "c-gate")
    s.add_gated_range(["m0", "+", "m1"], sub("v", 1), 0, 255, "g")
    s.propagate()
    assert s.interval("v") is None
    s.add_premise(sub("c", 1), "c-on")
    s.propagate()
    assert s.interval("v")[:2] == (1, 256)


def test_a_nonzero_constant_gate_opens():
    """m reads 2, so m - 1 = 0 fails, but m is a nonzero constant."""
    s = solver("m", "v")
    s.add_gated_range("m", sub("v", 1), 0, 255, "g")
    s.add_premise(sub("m", 2), "two")
    s.propagate()
    assert s.interval("v")[:2] == (1, 256)


def test_a_gate_whose_g_minus_1_has_no_linear_variable_stays_closed():
    """m * m - 1 = 0 is proved (rule N), but m occurs in it only squared, so
    no Match states it as m - t = 0, and no rule turns 1 != 0 into
    m * m != 0: the gate m * m != 0 => x in [0, 15] stays closed."""
    s = solver("m", "x")
    s.add_gated_range(mul("m", "m"), "x", 0, 15, "g")
    s.add_premise(sub(mul("m", "m"), 1), "square")
    s.propagate()
    assert isinstance(s.implies(sub(mul("m", "m"), 1)), Implied)
    assert s.interval("x") is None
    assert (s.gated_ranges_opened, s.gated_ranges_declined) == (0, 1)
    assert not any(e.rule == "OpenGate" for e in s.log._entries.values())


def test_a_declined_gate_is_tested_again_only_once_its_gate_reads_otherwise(monkeypatch):
    """A premise over m queues the declined gate m * m != 0 again; g reads as
    it did, so the cheap check is not asked. Once m = 1, g reads 1, a
    nonzero constant, and the gate opens."""
    s = solver("m", "x", "y")
    s.add_gated_range(mul("m", "m"), "x", 0, 15, "g")
    s.add_premise(sub(mul("m", "m"), 1), "square")
    s.propagate()
    asked = []
    cheap = PolySolver._cheap_check
    monkeypatch.setattr(PolySolver, "_cheap_check", lambda self, k: asked.append(k) or cheap(self, k))
    s.add_premise(sub(mul("m", "y"), "y"), "my")
    s.propagate()
    assert not asked and (s.gated_ranges_opened, s.gated_ranges_declined) == (0, 1)
    s.add_premise(sub("m", 1), "one")
    s.propagate()
    assert s.gated_ranges_opened == 1 and s.interval("x")[:2] == (0, 15)


def test_a_zero_gate_never_opens():
    s = gated()
    s.add_premise("m", "off")
    s.propagate()
    assert s.interval("v") is None and s.gated_ranges_opened == 0


def test_a_bare_name_gets_the_range_itself():
    s = solver("m", "x")
    s.add_gated_range("m", "x", 0, 15, "g")
    s.add_premise(sub("m", 1), "on")
    s.propagate()
    assert s.interval("x")[:2] == (0, 15)
    assert isinstance(s.bounded("x", 15), Implied)


def test_add_solved_all_opens_too():
    s = gated()
    s.add_premise(sub("m", 1), "on")
    s.add_solved_all([])
    assert s.interval("v")[:2] == (1, 256)


def test_opens_in_a_fork_and_stays_closed_outside():
    """f := Cond(c, 0, w). In the fork c != 0, c * (1 - m) gives m = 1, so the
    gated range opens: v in [1, 256], v != 0, and w * v = 0 gives w = 0."""
    s = solver("c", "m", "v", "w")
    s.add_premise(mul("c", sub("c", 1)), "bool:c")
    s.add_premise(mul("c", sub(1, "m")), "c-gate")
    s.add_premise(mul("w", "v"), "wv")
    s.add_gated_range("m", sub("v", 1), 0, 255, "g")
    s.propagate()
    defs = s.make_defs({"f": Cond("c", 0, "w")})
    v = s.implies("f", defs)
    # w is pinned to 0 in the fork, so g is among what that rests on.
    assert isinstance(v, Implied) and "g" in v.premises + v.solved
    assert s.gated_ranges_opened == 0 and s.gated_ranges_opened_in_forks >= 1
    assert s.interval("v") is None


def test_the_fork_proves_nothing_without_it():
    s = solver("c", "m", "v", "w", gated_ranges=False)
    s.add_premise(mul("c", sub("c", 1)), "bool:c")
    s.add_premise(mul("c", sub(1, "m")), "c-gate")
    s.add_premise(mul("w", "v"), "wv")
    s.add_gated_range("m", sub("v", 1), 0, 255, "g")
    s.propagate()
    defs = s.make_defs({"f": Cond("c", 0, "w")})
    assert isinstance(s.implies("f", defs), Unknown)
    assert s.gated_ranges == 0


def test_switched_off_keeps_nothing():
    s = gated(gated_ranges=False)
    s.add_premise(sub("m", 1), "on")
    s.propagate()
    assert s.interval("v") is None and s.gated_ranges == 0


def test_bad_inputs():
    s = solver("m", "v")
    with pytest.raises(ValueError):
        s.add_gated_range("m", "v", 5, 4, "bad")
    with pytest.raises(UndefinedVariable):
        s.add_gated_range("m", "u", 0, 1, "undeclared")
    s.add_gated_range("m", "v", 0, 1, "g")
    with pytest.raises(ValueError):
        s.add_gated_range("m", "v", 0, 1, "g")
