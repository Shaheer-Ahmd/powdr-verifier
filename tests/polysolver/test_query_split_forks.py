"""Rule QC's fork tier: a case the cheap check misses is checked in a fork with the
query's finite-set variables fixed, where propagation may prove the query."""

from src.polysolver import Implied, PolySolver, Unknown, VarTable
from src.polysolver import solver as solver_module

from .test_spec import mul, sub


def chain(**kw):
    """c in {0, 1}; c (1 - a) = 0 and a x = 0. With c = 1, D pins a = 1 and then
    x = 0, so c x = 0. No premise has c x's key, and a is free, so only a fork
    for c = 1 shows it."""
    s = PolySolver(VarTable(), declared=["c", "a", "x"], **kw)
    s.add_premise(mul("c", sub("c", 1)), "bool:c")
    s.add_premise(mul("c", sub(1, "a")), "c-a")
    s.add_premise(mul("a", "x"), "a-x")
    s.propagate()
    return s


def test_a_fork_proves_the_case_the_cheap_check_misses():
    s = chain()
    v = s.implies(mul("c", "x"))
    assert isinstance(v, Implied) and v.rule == "qc-split"
    assert "assume case c = 1" in v.premises + v.solved
    assert (s.query_split_forks, s.query_split_fork_proved) == (1, 1)


def test_without_the_fork_tier_it_is_unknown():
    s = chain(query_split_forks=False)
    assert isinstance(s.implies(mul("c", "x")), Unknown)
    assert s.query_split_forks == 0


def test_a_false_query_stays_unknown():
    s = chain()
    assert isinstance(s.implies(mul("c", "a")), Unknown)  # c = 1 gives a = 1


def test_over_the_cap_no_fork_is_made(monkeypatch):
    monkeypatch.setattr(solver_module, "QC_FORK_CAP", 0)
    s = chain()
    assert isinstance(s.implies(mul("c", "x")), Unknown)
    assert s.query_split_forks == 0 and s.query_split_capped >= 1


def test_the_fork_opens_a_gated_range():
    """c = 1 gives m = 1 (c (1 - m) = 0), which opens m != 0 => v - 1 in [0, 255];
    then v in [1, 256] is nonzero, so v s = 0 gives s = 0: c s = 0."""
    s = PolySolver(VarTable(), declared=["c", "m", "v", "s"])
    s.add_premise(mul("c", sub("c", 1)), "bool:c")
    s.add_premise(mul("m", sub("m", 1)), "bool:m")
    s.add_premise(mul("c", sub(1, "m")), "c-m")
    s.add_premise(mul("v", "s"), "v-s")
    s.add_gated_range("m", sub("v", 1), 0, 255, "g")
    s.propagate()
    v = s.implies(mul("c", "s"))
    assert isinstance(v, Implied) and v.rule == "qc-split"
    assert "g" in v.premises + v.solved
    assert s.gated_ranges_opened == 0  # it opened in the fork only
