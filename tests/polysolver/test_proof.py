"""The derivation log: entries, leaves, scopes and what a root reaches."""

import pytest

from src.polysolver import poly as P
from src.polysolver.proof import (
    RULES,
    Bottom,
    EqZero,
    InDomain,
    Log,
    NonZero,
    Range,
    Variable,
)

p = 2013265921
X, Y = 0, 1


def poly(*terms):
    """A frozen polynomial from (coeff, var or None) pairs."""
    a: dict = {}
    for c, v in terms:
        a = P.add(a, P.var_poly(v) if v is not None else P.const(1, p), p, c)
    return P.freeze(a)


def test_freeze_is_order_free_and_not_monic():
    a = P.add(P.scale(P.var_poly(X), 2, p), P.const(3, p), p)
    b = {(): 3, ((X, 1),): 2}
    assert P.freeze(a) == P.freeze(b) == ((((X, 1),), 2), ((), 3))
    assert dict(P.freeze(a)) == a


def test_meet_chain_rests_on_both_inputs():
    log = Log()
    a = log.leaf("Input", InDomain(poly((1, X)), 0, 255), tag="r1")
    b = log.leaf("Input", InDomain(poly((1, X)), 3, 300), tag="r2")
    m = log.derive("Meet", InDomain(poly((1, X)), 3, 255), (a, b))
    assert log.leaves(m) == {a, b}
    assert log.reach(m) == [a, b, m]
    assert not log.scope(m) and not log.holes(m)
    assert log[m].premises == (a, b) and log[a].data == {"tag": "r1"}


def test_unknown_rule_or_premise_is_refused():
    log = Log()
    with pytest.raises(ValueError):
        log.derive("Guess", Bottom())
    with pytest.raises(ValueError):
        log.leaf("Meet", Bottom())
    with pytest.raises(KeyError):
        log.derive("Pin", EqZero(poly((1, X))), (42,))


def test_the_rules_are_the_calculus_s():
    assert len(RULES) == 43
    assert {"FullRange", "NonzeroConst", "ExFalso", "NonzeroInterval", "IntBound"} <= RULES
    log = Log()
    d = log.leaf("Input", Range(poly((1, X)), 0, 255), tag="r")
    g = poly((1, X), (256, None))
    assert log.derive("NonzeroInterval", NonZero(g), (d,), j=0) in log
    for gone in ("NonzeroRange", "Empty", "IntBoundOpen", "MatchNonzero"):
        with pytest.raises(ValueError):
            log.derive(gone, Bottom(), (d,))


def test_a_rewrite_reads_one_equation_and_one_fact():
    log = Log()
    eq = log.leaf("Input", EqZero(poly((1, X), (-1, Y))), tag="x = y")
    d = log.leaf("Input", Range(poly((1, X)), 0, 255), tag="r")
    on_y = log.derive("Rewrite", Range(poly((1, Y)), 0, 255), (eq, d), x=Variable(X))
    assert log[on_y].premises == (eq, d)
    with pytest.raises(ValueError):
        log.derive("Rewrite", Range(poly((1, Y)), 0, 255), (eq, eq, d), x=Variable(X))
    with pytest.raises(ValueError):
        log.derive("Rewrite", Range(poly((1, Y)), 0, 255), (d,), x=Variable(X))


def test_fork_reads_its_parent_and_is_scoped_by_its_assumption():
    log = Log()
    x = log.leaf("Input", InDomain(poly((1, X)), 0, 1), tag="r")
    fork = log.child()
    psi = fork.leaf("Assume", EqZero(poly((1, X), (-1, Y))), tag="assume x = y")
    z = fork.derive("Rewrite", InDomain(poly((1, Y)), 0, 1), (psi, x), x=Variable(X))
    assert fork.scope(z) == {psi} and fork.leaves(z) == {psi, x}
    assert z not in log and x in fork
    # Ids come from one counter: a later parent entry never reuses a fork's id.
    later = log.leaf("Input", EqZero(poly((1, Y))), tag="c")
    assert later > z
    # An entry made in the fork from the parent's facts alone holds everywhere.
    w = fork.derive("Weaken", InDomain(poly((1, X)), 0, 5), (x,))
    assert not fork.scope(w)


def test_holes_mark_an_incomplete_derivation():
    log = Log()
    h = log.hole(EqZero(poly((1, X))), site="_rule_s", tags=("c3",))
    q = log.derive("Match", EqZero(poly((2, X))), (h,), c=2)
    assert log.holes(q) == {h} and log[h].data == {"site": "_rule_s", "tags": ("c3",)}


def test_a_long_chain_needs_no_recursion():
    log = Log()
    i = log.leaf("Input", InDomain(poly((1, X)), 0, 100_000), tag="r")
    first = i
    for hi in range(99_999, 90_000, -1):
        j = log.leaf("Input", InDomain(poly((1, X)), 0, hi), tag=f"r{hi}")
        i = log.derive("Meet", InDomain(poly((1, X)), 0, hi), (i, j))
    assert first in log.leaves(i) and len(log.leaves(i)) == 10_000
