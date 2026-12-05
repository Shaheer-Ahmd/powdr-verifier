"""Rule QC's fork tier: a case the cheap check misses is checked in a fork with the
query's finite-set variables fixed, where propagation may prove the query."""

from src.polysolver import Implied, PolySolver, Unknown, VarTable
from src.polysolver import poly as P
from src.polysolver.defs import NO_DEFS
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


def test_the_verdict_keeps_no_fork():
    # The verdict is cached, so it keeps, of the fork that proved the case
    # c = 1, only the entries the fork's proof reaches; the parent's log
    # holds none of them until the verdict's proof is made.
    s = chain()
    c, x = (P.var_poly(s.table.var(n)) for n in ("c", "x"))
    v = s._rule_qc(P.zkey(P.mul(c, x, s.p), s.p))
    assert isinstance(v, Implied) and s.forks == 1
    how = v.proof.args[-1]
    (kept,) = (a for a in how.values() if isinstance(a, tuple))
    assert not any(isinstance(part, PolySolver) for part in kept)
    assert kept.root in kept.log and kept.root not in s.log
    assert all(s.log[j].rule != "Assume" for j in s.log._entries)
    root = s.proof_of(v)
    assert kept.root in s.log and not s.log.holes(root)


def test_rule_l_reads_its_parts_by_the_cheap_check_alone():
    # x (c + a): the part x c holds only by rule QC, whose verdict is cached
    # once c x is asked; rule L asks the cheap check, which does not prove
    # it, so the sum is not rule L's. The full check proves it by QC.
    s = chain()
    assert s.implies(mul("c", "x")).rule == "qc-split"
    q = mul("x", ["c", "+", "a"])
    assert isinstance(s._rule_l(q, NO_DEFS), Unknown)
    v = s.implies(q)
    assert isinstance(v, Implied) and v.rule == "qc-split"


def test_the_cheap_check_behind_a_full_check_verdict_is_cached_apart(monkeypatch):
    # The cache holds QC's verdict on c x; the cheap check alone is asked
    # once, its Unknown kept until the store changes, its Implied for good.
    s = chain()
    k = P.zkey(P.mul(*(P.var_poly(s.table.var(n)) for n in ("c", "x")), s.p), s.p)
    assert s.implies(mul("c", "x")).rule == "qc-split"
    asked = []
    decide = PolySolver._decide
    monkeypatch.setattr(PolySolver, "_decide", lambda self, key: asked.append(key) or decide(self, key))
    assert isinstance(s._cheap_check(k), Unknown) and isinstance(s._cheap_check(k), Unknown)
    assert asked == [k]
    s.add_premise(mul("c", "x"), "cx")
    assert s._cheap_check(k).rule == "normalize" and s._cheap_check(k).rule == "normalize"
    assert asked == [k, k] and s._implied[k].rule == "qc-split"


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
