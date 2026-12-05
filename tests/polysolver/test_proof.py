"""The derivation log: entries, leaves, scopes and what a root reaches."""

import pytest

from src.polysolver import poly as P
from src.polysolver.proof import (
    RULES,
    Bottom,
    EqZero,
    InSet,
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
    a = log.leaf("Input", Range(poly((1, X)), 0, 255), tag="r1")
    b = log.leaf("Input", Range(poly((1, X)), 3, 300), tag="r2")
    m = log.derive("Meet", Range(poly((1, X)), 3, 255), (a, b))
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
    x = log.leaf("Input", Range(poly((1, X)), 0, 1), tag="r")
    fork = log.child()
    psi = fork.leaf("Assume", EqZero(poly((1, X), (-1, Y))), tag="assume x = y")
    z = fork.derive("Rewrite", Range(poly((1, Y)), 0, 1), (psi, x), x=Variable(X))
    assert fork.scope(z) == {psi} and fork.leaves(z) == {psi, x}
    assert z not in log and x in fork
    # Ids come from one counter: a later parent entry never reuses a fork's id.
    later = log.leaf("Input", EqZero(poly((1, Y))), tag="c")
    assert later > z
    # An entry made in the fork from the parent's facts alone holds everywhere.
    w = fork.derive("Weaken", Range(poly((1, X)), 0, 5), (x,))
    assert not fork.scope(w)


def test_holes_mark_an_incomplete_derivation():
    log = Log()
    h = log.hole(EqZero(poly((1, X))), site="_rule_s", tags=("c3",))
    q = log.derive("Match", EqZero(poly((2, X))), (h,), c=2)
    assert log.holes(q) == {h} and log[h].data == {"site": "_rule_s", "tags": ("c3",)}


def test_a_long_chain_needs_no_recursion():
    log = Log()
    i = log.leaf("Input", Range(poly((1, X)), 0, 100_000), tag="r")
    first = i
    for hi in range(99_999, 90_000, -1):
        j = log.leaf("Input", Range(poly((1, X)), 0, hi), tag=f"r{hi}")
        i = log.derive("Meet", Range(poly((1, X)), 0, hi), (i, j))
    assert first in log.leaves(i) and len(log.leaves(i)) == 10_000


def test_a_split_cites_its_forks_adopted_entries_and_discharges_their_assumptions():
    # Two forks of one log, for x = 0 and x != 0, each prove y = 0 from their
    # assumption. The parent adopts each fork's proof (only what it reaches)
    # and the Assume leaf, and Split cites both: its scope has neither leaf.
    log = Log()
    c = log.leaf("Input", EqZero(poly((1, Y), (-1, X))), tag="y = x")
    zero, nonzero = log.child(), log.child()
    psi0 = zero.leaf("Assume", EqZero(poly((1, X))), tag="assume x = 0")
    unused = zero.leaf("Input", Range(poly((1, Y)), 0, 1), tag="unread")
    y0 = zero.derive("Rewrite", EqZero(poly((1, Y))), (psi0, c), x=Variable(X))
    psi1 = nonzero.leaf("Assume", NonZero(poly((1, X))), tag="assume x != 0")
    y1 = nonzero.hole(EqZero(poly((1, Y))), site="_rule_s", tags=("assume x != 0",))
    assert zero.scope(y0) == {psi0} and y0 not in log
    log.adopt(zero, y0)
    log.adopt(nonzero, y1)
    log.adopt(nonzero, psi1)
    assert y0 in log and psi0 in log and y1 in log and psi1 in log and unused not in log
    assert log.scope(y0) == {psi0}  # an adopted entry keeps its scope
    split = log.derive("Split", EqZero(poly((1, Y))), (y0, y1), discharges=[psi0, psi1])
    # The Split rests on neither assumption: psi0, which y0 reads, is discharged.
    assert not log.scope(split) and log.leaves(split) == {c, y1}
    # A premise's assumption must be an Assume leaf, one per premise.
    with pytest.raises(ValueError):
        log.derive("Split", EqZero(poly((1, Y))), (y0, y1), discharges=[psi0])
    with pytest.raises(ValueError):
        log.derive("Split", EqZero(poly((1, Y))), (y0, y1), discharges=[psi0, c])
    with pytest.raises(ValueError):
        zero.child().adopt(zero, y0)  # only a log's own fork


def test_kept_holds_only_what_a_forks_roots_reach_and_the_parent_adopts_from_it():
    # A fork's proof y = 0 rests on its assumption and a parent's entry; a
    # leaf it never reads goes. The kept log has the fork's parent, so the
    # parent adopts from it as from the fork, which can then go.
    log = Log()
    c = log.leaf("Input", EqZero(poly((1, Y), (-1, X))), tag="y = x")
    fork = log.child()
    psi = fork.leaf("Assume", EqZero(poly((1, X))), tag="assume x = 0")
    unused = fork.leaf("Input", Range(poly((1, Y)), 0, 1), tag="unread")
    y = fork.derive("Rewrite", EqZero(poly((1, Y))), (psi, c), x=Variable(X))
    kept = fork.kept((y, psi))
    assert kept.parent is log and len(kept) == 2 and unused not in kept and c in kept
    assert kept.scope(y) == {psi} and y not in log
    log.adopt(kept, y)
    assert y in log and psi in log and unused not in log and log.scope(y) == {psi}


def test_a_split_discharges_each_premises_own_assumption_only():
    # A premise that rests on another assumption than its own keeps it.
    log = Log()
    outer = log.child()
    a = outer.leaf("Assume", EqZero(poly((1, Y))), tag="assume y = 0")
    zero, nonzero = outer.child(), outer.child()
    psi0 = zero.leaf("Assume", EqZero(poly((1, X))), tag="assume x = 0")
    p0 = zero.derive("Rewrite", EqZero(poly((1, Y), (1, X))), (psi0, a), x=Variable(X))
    psi1 = nonzero.leaf("Assume", NonZero(poly((1, X))), tag="assume x != 0")
    p1 = nonzero.hole(EqZero(poly((1, Y), (1, X))), site="_rule_s", tags=())
    outer.adopt(zero, p0)
    outer.adopt(nonzero, psi1)
    outer.adopt(nonzero, p1)
    split = outer.derive("Split", EqZero(poly((1, Y), (1, X))), (p0, p1), discharges=[psi0, psi1])
    assert outer.scope(split) == {a}


def test_cases_discharges_a_list_of_leaves_per_case():
    # x, y in {0, 1} with x + y - 1 = 0: the cases (0, 1) and (1, 0). Each
    # case proves x y = 0 from its leaves x - a(x) = 0 and y - a(y) = 0 (one
    # it reads, one it does not); the Cases discharges both lists, and its
    # scope keeps only what a case rests on besides them: here a fork's
    # assumption z = 0. (The log checks no rule's arithmetic.)
    log = Log()
    outer = log.child()
    other = outer.leaf("Assume", EqZero(poly((1, 2))), tag="assume z = 0")
    c = outer.leaf("Input", EqZero(poly((1, X), (1, Y), (-1, None))), tag="sum")
    sets = [outer.leaf("Input", InSet(poly((1, v)), frozenset({0, 1})), tag=f"set {v}") for v in (X, Y)]
    goal = EqZero(P.freeze({((X, 1), (Y, 1)): 1}))
    leaves = {
        (v, a): outer.leaf("Assume", EqZero(poly((1, v), (-a, None))), tag=f"{v} = {a}")
        for v in (X, Y)
        for a in (0, 1)
    }
    p0 = outer.hole(goal, site="_rule_s", tags=())
    p0 = outer.derive("Rewrite", goal, (leaves[(X, 0)], p0), x=Variable(X))
    p1 = outer.derive("Rewrite", goal, (leaves[(Y, 0)], other), x=Variable(Y))
    gone = [[leaves[(X, 0)], leaves[(Y, 1)]], [leaves[(X, 1)], leaves[(Y, 0)]]]
    data = {"vars": [Variable(X), Variable(Y)], "cases": [[0, 1], [1, 0]], "discharges": gone}
    cases = outer.derive("Cases", goal, (c, *sets, p0, p1), **data)
    assert outer.scope(p1) == {leaves[(Y, 0)], other} and outer.scope(cases) == {other}
    # Per case a list of Assume leaves, one list per case.
    for bad in ([gone[0]], [*gone, gone[0]], [leaves[(X, 0)], leaves[(X, 1)]], [gone[0], [c, leaves[(Y, 0)]]]):
        with pytest.raises(ValueError):
            outer.derive("Cases", goal, (c, *sets, p0, p1), **{**data, "discharges": bad})
    # Adopting the Cases brings every leaf it discharges, read by a case or not.
    log.adopt(outer, cases)
    assert all(j in log for j in leaves.values()) and other in log
    assert sorted(log[cases].discharged()) == sorted(leaves.values())


def test_define_discharges_its_name_leaf():
    # The Name leaf r - x = 0 (variable 2 is r) carries x in [0, 3] onto r
    # and back by two Rewrites: a fact without r that rests on the leaf.
    # Define discharges it, and the root rests on the Input leaf alone.
    R = 2
    log = Log()
    name = log.leaf("Name", EqZero(poly((1, R), (-1, X))), tag="#range:x")
    given = log.leaf("Input", Range(poly((1, X)), 0, 3), tag="rx")
    on_r = log.derive("Rewrite", Range(poly((1, R)), 0, 3), (name, given), x=Variable(R))
    back = log.derive("Rewrite", Range(poly((1, X)), 0, 3), (name, on_r), x=Variable(R))
    assert log.leaves(back) == {name, given}
    defined = log.derive("Define", log[back].fact, (back,), r=Variable(R), discharges=[name])
    assert log.leaves(defined) == {given} and log[defined].discharged() == [name]
    assert not log.scope(defined)
    # One premise, and its Name leaf; r named in the data.
    with pytest.raises(ValueError):
        log.derive("Define", log[back].fact, (back,), r=Variable(R), discharges=[given])
    with pytest.raises(ValueError):
        log.derive("Define", log[back].fact, (back, on_r), r=Variable(R), discharges=[name, name])
    with pytest.raises(ValueError):
        log.derive("Define", log[back].fact, (back,), discharges=[name])


def test_a_leaf_discharged_on_one_path_is_left_on_another():
    # A Define over one premise of a Meet discharges the name there only: the
    # Meet's other premise reads the Name leaf too, so the Meet rests on it.
    R = 2
    log = Log()
    name = log.leaf("Name", EqZero(poly((1, R), (-1, X))), tag="#range:x")
    given = log.leaf("Input", Range(poly((1, X)), 0, 3), tag="rx")
    on_r = log.derive("Rewrite", Range(poly((1, R)), 0, 3), (name, given), x=Variable(R))
    back = log.derive("Rewrite", Range(poly((1, X)), 0, 3), (name, on_r), x=Variable(R))
    defined = log.derive("Define", log[back].fact, (back,), r=Variable(R), discharges=[name])
    met = log.derive("Meet", Range(poly((1, X)), 0, 3), (defined, back))
    assert log.leaves(met) == {name, given}
