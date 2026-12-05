"""The tests' log check (tests/log_check.py) rejects an entry its rule does not give.

Each case adds one entry to a solver's log and runs check_log: a right
entry passes, a wrong one fails on that entry. The entry is then taken
out again, so that the log is as the solver made it for the conftest's
own check of every solver a test makes.
"""

import pytest

from src.polysolver import PolySolver, VarTable
from src.polysolver import poly as P
from src.polysolver.proof import Bottom, EqZero, InSet, NonZero, Polynomial, Range
from tests.log_check import check_log


def _solver():
    """x - 2 = 0 (so x in {2}) and y in [0, 10], over x, y and z."""
    s = PolySolver(VarTable(), ["x", "y", "z"])
    s.add_premise(["x", "-", 2], "x2")
    s.add_range("y", 0, 10, "ry")
    return s


def _poly(s, *terms):
    """sum c * (the product of the named variables), each term (c, name, ...); frozen."""
    a: dict = {}
    for c, *names in terms:
        m = P.const(c, s.p)
        for n in names:
            m = P.mul(m, P.var_poly(s.table.var(n)), s.p)
        a = P.add(a, m, s.p)
    return P.freeze(a)


def _given(s, fact):
    """A leaf for ``fact``, to stand as a premise: a Hole, which check_log allows."""
    return s.log.hole(fact, "test", ())


# Rule -> the entries to try, each (premises, fact, data, right). The wrong
# ones are what the review of check_log found it accepted, and their
# neighbours: each is wrong in one place only.
def _zero(s):
    return [((), EqZero(()), {}, True), ((), EqZero(_poly(s, (1, "y"))), {}, False)]


def _match(s):
    prem = s._premises[0].entry  # x - 2 = 0
    return [
        ((prem,), EqZero(_poly(s, (5, "x"), (-10,))), {"c": 5}, True),
        ((prem,), EqZero(_poly(s, (1, "y"), (-1,))), {"c": 5}, False),
        ((prem,), EqZero(_poly(s, (5, "x"), (-10,))), {"c": 3}, False),
    ]


def _sum_split(s):
    prems = (_given(s, EqZero(_poly(s, (1, "z", "x")))), _given(s, EqZero(_poly(s, (1, "z", "y")))))
    return [
        (prems, EqZero(_poly(s, (1, "z", "x"), (1, "z", "y"))), {}, True),
        (prems, EqZero(_poly(s, (1, "z", "x"))), {}, False),
    ]


def _full_range(s):
    y = _poly(s, (1, "y"))
    return [((), Range(y, 0, s.p - 1), {}, True), ((), Range(y, 0, 5), {}, False)]


def _hull(s):
    x_set = s._domains[s.table.var("x")].set_entry  # x in {2}
    x, y = _poly(s, (1, "x")), _poly(s, (1, "y"))
    return [
        ((x_set,), Range(x, 2, 2), {}, True),
        ((x_set,), Range(y, 0, 0), {}, False),
        ((x_set,), Range(y, 2, 2), {}, False),
        ((x_set,), Range(x, 0, 2), {}, False),
    ]


def _enumerate(s):
    y_range = s._domains[s.table.var("y")].range_entry  # y in [0, 10]
    y = _poly(s, (1, "y"))
    return [
        ((y_range,), InSet(y, frozenset(range(11))), {}, True),
        ((y_range,), InSet(y, frozenset({7})), {}, False),
        ((y_range,), InSet(_poly(s, (1, "x")), frozenset(range(11))), {}, False),
    ]


def _meet(s):
    y_range = s._domains[s.table.var("y")].range_entry
    other = _given(s, Range(_poly(s, (1, "y")), 3, 20))
    y = _poly(s, (1, "y"))
    return [
        ((y_range, other), Range(y, 3, 10), {}, True),
        ((y_range, y_range), Range(y, 3, 4), {}, False),
        ((y_range, other), Range(_poly(s, (1, "x")), 3, 10), {}, False),
    ]


def _meet_set(s):
    x = _poly(s, (1, "x"))
    prems = (_given(s, InSet(x, frozenset({1, 2}))), _given(s, InSet(x, frozenset({2, 3}))))
    return [
        (prems, InSet(x, frozenset({2})), {}, True),
        (prems, InSet(x, frozenset({1, 2, 3})), {}, False),
        (prems, InSet(_poly(s, (1, "y")), frozenset({2})), {}, False),
    ]


def _filter(s):
    x = _poly(s, (1, "x"))
    prems = (_given(s, InSet(x, frozenset({1, 2, 300}))), _given(s, Range(x, 0, 255)))
    return [
        (prems, InSet(x, frozenset({1, 2})), {}, True),
        (prems, InSet(x, frozenset({1, 2, 300})), {}, False),
        (prems, InSet(_poly(s, (1, "y")), frozenset({1, 2})), {}, False),
    ]


def _pin(s):
    x_set = s._domains[s.table.var("x")].set_entry  # x in {2}
    y_range = s._domains[s.table.var("y")].range_entry
    return [
        ((x_set,), EqZero(_poly(s, (1, "x"), (-2,))), {}, True),
        ((x_set,), EqZero(_poly(s, (1, "y"), (-9,))), {}, False),
        ((y_range,), EqZero(_poly(s, (1, "y"), (-9,))), {}, False),
    ]


def _invert(s):
    prem = _given(s, InSet(_poly(s, (3, "y"), (1,)), frozenset({7})))  # 3y + 1 in {7}
    y = _poly(s, (1, "y"))
    return [
        ((prem,), InSet(y, frozenset({2})), {"a": 3, "b": 1}, True),
        ((prem,), InSet(y, frozenset({3})), {"a": 3, "b": 1}, False),
        ((prem,), InSet(y, frozenset({3})), {"a": 2, "b": 1}, False),  # 2 * 3 + 1 is 7, but not the premise
    ]


def _nonzero_mul(s):
    three = s._nonzero_const(3)
    prems = (_given(s, NonZero(_poly(s, (1, "x")))), _given(s, NonZero(_poly(s, (1, "y"), (-1,)))))
    return [
        ((three, three), NonZero(_poly(s, (9,))), {}, True),
        (prems, NonZero(_poly(s, (1, "x", "y"), (-1, "x"))), {}, True),
        ((three, three), NonZero(_poly(s, (1, "y"))), {}, False),
        (prems, NonZero(_poly(s, (1, "x", "y"))), {}, False),
    ]


def _cancel(s):
    prem = s._premises[0].entry  # x - 2 = 0
    product = _given(s, EqZero(_poly(s, (1, "x", "y"), (-2, "y"))))  # (x - 2) * y = 0
    y_nonzero = _given(s, NonZero(_poly(s, (1, "y"))))
    return [
        ((product, y_nonzero), EqZero(_poly(s, (1, "x"), (-2,))), {}, True),
        ((prem, s._nonzero_const(3)), EqZero(_poly(s, (1, "y"))), {}, False),
        ((product, y_nonzero), EqZero(_poly(s, (1, "y"))), {}, False),
    ]


def _roots(s):
    prem = s._premises[0].entry  # x - 2 = 0
    product = _given(s, EqZero(_poly(s, (2, "x", "x"), (-2, "x"))))  # 2 * x * (x - 1) = 0
    x, y = _poly(s, (1, "x")), _poly(s, (1, "y"))
    p = s.p
    return [
        ((prem,), InSet(x, frozenset({2})), {"c": 1, "factors": ((1, p - 2),)}, True),
        ((product,), InSet(x, frozenset({0, 1})), {"c": 2, "factors": ((1, 0), (1, p - 1))}, True),
        ((prem,), InSet(y, frozenset({7})), {"c": 1, "factors": ((1, p - 7),)}, False),
        ((prem,), InSet(y, frozenset({2})), {"c": 1, "factors": ((1, p - 2),)}, False),  # the premise is about x
        ((prem,), InSet(_poly(s, (2, "x")), frozenset({2})), {"c": 1, "factors": ((1, p - 2),)}, False),
        ((product,), InSet(x, frozenset({0, 1})), {"c": 1, "factors": ((1, 0), (1, p - 1))}, False),
    ]


def _no_wrap(s):
    prem = s._premises[0].entry  # x - 2 = 0
    y_range = s._domains[s.table.var("y")].range_entry
    zero = _given(s, EqZero(_poly(s, (1, "z", "x"), (1, "z", "y"))))  # z * (x + y) = 0
    x_range = _given(s, Range(_poly(s, (1, "x")), 0, 10))
    z = Polynomial(_poly(s, (1, "z")))
    data = {"c": (1, 1), "d": (), "T": 0, "G": z, "bound": 20}
    return [
        ((zero, x_range, y_range), EqZero(_poly(s, (1, "z", "x"))), data, True),
        ((zero, x_range, y_range), EqZero(_poly(s, (1, "z", "y"))), {**data, "T": 1}, True),
        ((zero, x_range, y_range), EqZero(_poly(s, (1, "z", "y"))), data, False),  # G * y is not G * T
        ((zero, x_range, y_range), EqZero(_poly(s, (1, "x", "x"))), {**data, "G": Polynomial(_poly(s, (1, "x")))}, False),
        ((prem, y_range), EqZero(_poly(s, (1, "y"))), {**data, "c": (1,), "G": Polynomial(_poly(s, (1, "x"))), "bound": 10}, False),
    ]


def _empty_set(s):
    x = _poly(s, (1, "x"))
    return [
        ((_given(s, InSet(x, frozenset())),), Bottom(), {}, True),
        ((_given(s, InSet(x, frozenset({2}))),), Bottom(), {}, False),
    ]


def _empty_range(s):
    y = _poly(s, (1, "y"))
    return [((_given(s, Range(y, 3, 2)),), Bottom(), {}, True), ((_given(s, Range(y, 2, 2)),), Bottom(), {}, False)]


CASES = {
    "Zero": _zero,
    "Match": _match,
    "SumSplit": _sum_split,
    "FullRange": _full_range,
    "Hull": _hull,
    "Enumerate": _enumerate,
    "Meet": _meet,
    "MeetSet": _meet_set,
    "Filter": _filter,
    "Pin": _pin,
    "Invert": _invert,
    "NonzeroMul": _nonzero_mul,
    "Cancel": _cancel,
    "Roots": _roots,
    "NoWrap": _no_wrap,
    "EmptySet": _empty_set,
    "EmptyRange": _empty_range,
}


@pytest.mark.parametrize("rule", list(CASES))
def test_check_log_rejects_a_wrong_entry(rule):
    s = _solver()
    check_log(s)
    for premises, fact, data, right in CASES[rule](s):
        i = s.log.derive(rule, fact, premises, **data)
        try:
            if right:
                check_log(s)
            else:
                with pytest.raises(AssertionError, match=rf"^{rule} {i}:"):
                    check_log(s)
        finally:
            del s.log._entries[i], s.log._scope[i]  # the log as the solver made it
