"""The store's writes and the log: what each record's entry is, while rules still leave Holes."""

import pytest

from src.polysolver import (
    AnyOf,
    Bounded,
    Cond,
    Implied,
    InvalidDefs,
    PolySolver,
    Quotient,
    UndefinedVariable,
    VarTable,
    Zero,
)
from src.polysolver import poly as P
from src.polysolver.proof import AnyOf as AnyOfFact
from src.polysolver.proof import (
    Bottom,
    Case,
    CaseDef,
    EqZero,
    Gated,
    InSet,
    IntRange,
    NonZero,
    OneHot,
    Polynomial,
    Range,
    Variable,
    Written,
)
from tests.log_check import check_rewrite

from .test_query_split import PRODUCTS, alignment
from .test_query_split_forks import chain


def rules(s, i):
    """(rule, [premises' rules]) of entry i."""
    e = s.log[i]
    return e.rule, [s.log[j].rule for j in e.premises]


def test_inputs_are_leaves_with_the_callers_tags():
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_premise(["x", "*", "y"], "c0")
    s.add_range("x", 0, 255, "rx")
    (prem,) = s._premises
    assert s.log[prem.entry].rule == "Input" and s.log[prem.entry].data == {"tag": "c0"}
    # x had no range: the caller's range meets FullRange, 0 <= x <= p - 1.
    d = s._domains[s.table.var("x")]
    assert rules(s, d.range_entry) == ("Meet", ["FullRange", "Input"]) and d.set_entry is None
    given = s.log[d.range_entry].premises[1]
    assert s.log[given].fact == Range(((((s.table.var("x"), 1),), 1),), 0, 255)


def test_a_narrowed_range_meets_the_old_one():
    s = PolySolver(VarTable(), declared=["x"])
    s.add_range("x", 0, 255, "a")
    s.add_range("x", 3, 300, "b")
    d = s._domains[s.table.var("x")]
    assert (d.lo, d.hi) == (3, 255)
    assert rules(s, d.range_entry) == ("Meet", ["Meet", "Input"])
    s.add_range("x", 0, 1000, "c")  # changes nothing: no entry for it
    assert s._domains[s.table.var("x")].range_entry == d.range_entry


def test_a_range_narrows_a_set_by_filter_and_hull():
    # x(x - 1)(x - 2) = 0 gives x the set {0, 1, 2} (Roots, Filter by
    # FullRange) and the range [0, 2] (Hull). The caller's 1 <= x <= 5 then
    # filters the set to {1, 2}, and Hull gives the range [1, 2].
    s = PolySolver(VarTable(), declared=["x"])
    s.add_premise([["x", "*", ["x", "-", 1]], "*", ["x", "-", 2]], "c")
    x = s.table.var("x")
    xt = ((((x, 1),), 1),)
    d = s._domains[x]
    assert d.values == {0, 1, 2} and (d.lo, d.hi) == (0, 2)
    assert rules(s, d.set_entry) == ("Filter", ["Roots", "FullRange"])
    s.add_range("x", 1, 5, "r")
    d = s._domains[x]
    assert d.values == {1, 2} and (d.lo, d.hi) == (1, 2)
    assert rules(s, d.set_entry) == ("Filter", ["Filter", "Input"])
    assert s.log[d.set_entry].fact == InSet(xt, frozenset({1, 2}))
    assert rules(s, d.range_entry) == ("Hull", ["Filter"])
    assert s.log[d.range_entry].fact == Range(xt, 1, 2)


def test_a_range_of_one_value_is_enumerated_then_pinned():
    # x has the range [5, 5] and no set: Enumerate gives x in {5}, and Pin x - 5 = 0.
    s = PolySolver(VarTable(), declared=["x"])
    s.add_range("x", 5, 5, "r")
    x = s.table.var("x")
    pin = s._solved_entry[x]
    assert rules(s, pin) == ("Pin", ["Enumerate"])
    (enumerated,) = s.log[pin].premises
    assert s.log[enumerated].fact == InSet(((((x, 1),), 1),), frozenset({5}))
    assert s.log[enumerated].premises == (s._domains[x].range_entry,)


def test_one_hot_select_then_one_hot_last():
    # A8's example: a, b, c in [0, 1] and a + b + c - 1 = 0 give onehot(a, b, c)
    # (OneHotSum). The selector b + 2c - 2 = 0 has weights 0, 1, 2 and c0 = -2,
    # so OneHotSelect gives a, b in {0} (their weights are not 2), and
    # OneHotLast c in {1}. Each is a set, met with the range: Filter, Hull.
    s = PolySolver(VarTable(), declared=["a", "b", "c"], integer_bounds=False)
    for n in "abc":
        s.add_range(n, 0, 1, f"r_{n}")
    s.add_premise([[["a", "+", "b"], "+", "c"], "-", 1], "sum")
    s.add_premise([["b", "+", [2, "*", "c"]], "-", 2], "sel")
    s.propagate()
    a, b, c = (s.table.var(n) for n in "abc")
    selects = []
    for x in (a, b):
        d = s._domains[x]
        assert d.values == {0} and (d.lo, d.hi) == (0, 0)
        assert rules(s, d.set_entry) == ("Filter", ["OneHotSelect", "Meet"])
        assert rules(s, d.range_entry) == ("Hull", ["Filter"])
        assert rules(s, s._solved_entry[x]) == ("Pin", ["Filter"])
        selects.append(s.log[d.set_entry].premises[0])
    onehot, key = s.log[selects[0]].premises
    assert s.log[onehot].fact.xs == (a, b, c) and s.log[s.log[key].premises[0]].data == {"tag": "sel"}
    assert s.log[selects[0]].data == {"c0": s.p - 2, "w": (0, 1, 2)}
    assert rules(s, onehot) == ("OneHotSum", ["Match", "Meet", "Meet", "Meet"])
    d = s._domains[c]
    assert d.values == {1} and rules(s, d.set_entry) == ("Filter", ["OneHotLast", "Meet"])
    last = s.log[s.log[d.set_entry].premises[0]]
    assert last.premises == (onehot, *selects) and last.fact == InSet(var(s, "c"), {1})
    for x in (a, b, c):
        assert not s.log.holes(s._solved_entry[x])


def test_a_group_record_is_one_hot_sum_and_kept_current():
    # a + b + c - 1 = 0 over a, b, c in [0, 1]: the group record's entry is
    # OneHotSum from the key and the three ranges. Once a - 0 = 0 pins a, the
    # group reads b + c - 1 = 0, and its record is OneHotSum again, from that
    # reading: a Rewrite of the key by a's equation.
    s = PolySolver(VarTable(), declared=["a", "b", "c"])
    for n in "abc":
        s.add_range(n, 0, 1, f"r_{n}")
    s.add_premise([[["a", "+", "b"], "+", "c"], "-", 1], "sum")
    s.propagate()
    a, b, c = (s.table.var(n) for n in "abc")
    (g,) = s._group_entry
    entry = s._group_entry[g]
    assert s.log[entry].fact == OneHot((a, b, c))
    key, *ranges = s.log[entry].premises
    assert s.log[key].fact == EqZero(poly(s, {"a": 1, "b": 1, "c": 1}, -1))
    assert ranges == [s._domains[x].range_entry for x in (a, b, c)]
    s.add_premise("a", "a is 0")
    s.propagate()
    entry = s._group_entry[g]
    assert s.log[entry].fact == OneHot((b, c)) and not s.log.holes(entry)
    key = s.log[entry].premises[0]
    assert s.log[key].fact == EqZero(poly(s, {"b": 1, "c": 1}, -1))
    assert s._solved_entry[a] in s.log.reach(key)


def test_pin_then_back_substitution():
    # y := x + 1 is accepted: rule N proves its key x - y + 1 from premise A,
    # and Match states it as y - x - 1 = 0. x - 5 = 0 gives x the set {5}
    # (Roots, then Filter by FullRange), Pin gives x = 5 from that set, and
    # y's value 6 is Rewrite of y's equation by x's, whose premises list x's
    # equation first.
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_premise([["y", "-", "x"], "-", 1], "A")
    s.add_solved_all([("y", ["x", "+", 1], "h:y")])
    s.add_premise(["x", "-", 5], "B")
    x, y = s.table.var("x"), s.table.var("y")
    pin = s._solved_entry[x]
    assert rules(s, pin) == ("Pin", ["Filter"])
    assert s.log[pin].premises == (s._domains[x].set_entry,)
    roots = s.log[s.log[pin].premises[0]].premises[0]
    assert s.log[roots].data == {"c": 1, "factors": ((1, s.p - 5),)}
    assert rules(s, s._solved_entry[y]) == ("Rewrite", ["Pin", "Match"])
    assert s.log[s._solved_entry[y]].fact == EqZero(((((y, 1),), 1), ((), s.p - 6)))
    assert not s.log.holes(s._solved_entry[y])


def test_a_named_range_is_rewritten_from_the_callers():
    # Start: the caller's a + b in [0, 255] is held as r - (a + b) = 0, a
    # Name leaf, and r in [0, 255], by Rewrite with it: r's first record.
    s = PolySolver(VarTable(), declared=["a", "b"])
    name = s.add_range_of(["a", "+", "b"], 0, 255, "r")
    d = s._domains[s.table.var(name)]
    assert rules(s, d.range_entry) == ("Rewrite", ["Name", "Input"])
    assert s.log[d.range_entry].fact == Range(var(s, name), 0, 255)
    assert s.log[s._premises[-1].entry].rule == "Name"
    assert s.log[s.log[d.range_entry].premises[1]].fact == Range(Written(["a", "+", "b"]), 0, 255)


def test_a_fork_assumption_is_scoped_and_stays_in_the_fork():
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_premise(["x", "*", "y"], "c")
    fork = s._assuming({((s.table.var("x"), 1),): 1}, {s.table.var("x")}, "assume x != 0", nonzero=True)
    (_, _, assumed) = fork._nonzero[-1]
    assert fork.log[assumed].rule == "Assume" and fork.log[assumed].fact == NonZero(
        ((((s.table.var("x"), 1),), 1),)
    )
    assert assumed not in s.log
    # The fork's copy of the premise is the parent's entry, not a new leaf.
    assert {p.entry for p in fork._premises} <= {p.entry for p in s._premises}


def test_a_query_through_a_definition_rests_on_its_def_leaf():
    # y := x + 1 is accepted; the query y - f, with f := x + 1, reads 0: Zero,
    # then Rewrites back to y - f as asked: y's equation writes y back into
    # 0 = 0, giving y - (x + 1) = 0, and f's definition writes f back. The
    # answer holds where f's definition does: its scope.
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_premise([["y", "-", "x"], "-", 1], "c")
    s.add_solved_all([("y", ["x", "+", 1], "h:y")])
    defs = s.make_defs({"f": ["x", "+", 1]})
    f, y = s.table.var("f"), s.table.var("y")
    v = s.implies(["y", "-", "f"], defs)
    root = s.log[s.proof_of(v)]
    assert root.rule == "Rewrite" and root.data["x"].v == f
    assert [s.log[i].rule for i in root.premises] == ["Def", "Rewrite"]
    inner = s.log[root.premises[1]]
    assert inner.data["x"].v == y and [s.log[i].rule for i in inner.premises] == ["Match", "Zero"]
    (d,) = s.log.scope(s.proof_of(v))
    assert s.log[d].data == {"tag": "f"} and s.log[d].fact == EqZero(  # f - x - 1
        ((((s.table.var("x"), 1),), s.p - 1), (((f, 1),), 1), ((), s.p - 1))
    )
    w = s.implies(["f", "-", "y"], defs)  # the same definition: the same leaf
    assert s.log.scope(s.proof_of(w)) == {d}


def test_a_reading_under_two_equations_is_two_rewrites():
    # x := a + 1 and y := 2b are accepted; the premise C, x * y - z, then reads
    # (a + 1) * 2b - z. Its reading is two Rewrites, one for each equation and
    # each the equation first: x's turns C into (a + 1) * y - z, written out,
    # and y's turns that into the reading, expanded.
    s = PolySolver(VarTable(), declared=["x", "y", "z", "a", "b"])
    s.add_premise(["x", "-", ["a", "+", 1]], "A")
    s.add_premise(["y", "-", [2, "*", "b"]], "B")
    s.add_solved_all([("x", ["a", "+", 1], "h:x"), ("y", [2, "*", "b"], "h:y")])
    c = s._add_premise([["x", "*", "y"], "-", "z"], "C")
    x, y = s.table.var("x"), s.table.var("y")
    assert set(s._solved) == {x, y}
    last = s.log[s._premise_reading(c)]
    assert last.rule == "Rewrite" and last.data["x"].v == y
    eq_y, mid = last.premises
    assert eq_y == s._solved_entry[y] and s.log[mid].rule == "Rewrite"
    first = s.log[mid]
    assert first.data["x"].v == x and first.premises == (s._solved_entry[x], s._premises[c].entry)
    assert first.fact == EqZero(Written([[[1, "+", [1, "*", "a"]], "*", "y"], "-", "z"]))
    assert dict(last.fact.e) == P.expand([["x", "*", "y"], "-", "z"], s._plain, s.p)  # 2ab + 2b - z
    for i in (mid, s._premise_reading(c)):
        check_rewrite(s, i)


def reached(s, i) -> set[str]:
    """The rules and leaves entry i's derivation uses."""
    return {s.log[j].rule for j in s.log.reach(i)}


def test_an_index_entry_rests_on_interval_and_nonzero_interval():
    # (a - f)(f + 256 - a) = 0 with a, f in [0, 255]: Interval gives
    # 1 <= N(f + 256 - a) <= 511 from a's and f's ranges, and NonzeroInterval
    # (j = 0) gives f + 256 - a != 0, which enters the index.
    s = PolySolver(VarTable(), declared=["a", "f"])
    s.add_range("a", 0, 255, "ra")
    s.add_range("f", 0, 255, "rf")
    s.add_premise([["a", "-", "f"], "*", [["f", "+", 256], "-", "a"]], "c")
    s.propagate()
    a, f = s.table.var("a"), s.table.var("f")
    ((e, _, entry),) = s._nonzero
    assert e == {((f, 1),): 1, ((a, 1),): s.p - 1, (): 256}
    assert rules(s, entry) == ("NonzeroInterval", ["Interval"]) and s.log[entry].data == {"j": 0}
    (interval,) = s.log[entry].premises
    assert s.log[interval].fact == IntRange(P.freeze(e), 1, 511)
    assert set(s.log[interval].premises) == {s._domains[a].range_entry, s._domains[f].range_entry}
    assert not s.log.holes(entry)


def test_accept_by_cancel_has_no_hole():
    # The caller's f = a: rule NZ proves f - a from the same premise, by
    # Cancel with the index entry f + 256 - a != 0. Accept stores f - a = 0
    # with that derivation, which rests on the caller's facts only.
    s = PolySolver(VarTable(), declared=["a", "f"])
    s.add_range("a", 0, 255, "ra")
    s.add_range("f", 0, 255, "rf")
    s.add_premise([["a", "-", "f"], "*", [["f", "+", 256], "-", "a"]], "c")
    (v,) = s.add_solved_all([("f", "a", "h:f")])
    assert isinstance(v, Implied) and v.rule == "nonzero-factor"
    entry = s._solved_entry[s.table.var("f")]
    assert not s.log.holes(entry)
    assert {"Interval", "NonzeroInterval", "Cancel"} <= reached(s, entry)
    assert {s.log[j].rule for j in s.log.leaves(entry)} == {"Input"}


def test_a_scaled_index_entry_goes_through_nonzero_mul():
    # f = 2^-1 x - y + 300 with x, y in [0, 255]: f's own interval holds
    # multiples of p, as 2^-1 is about -p/2, but 2f = x - 2y + 600 lies in
    # [90, 855]. Interval and NonzeroInterval give 2f != 0, and NonzeroMul
    # by 2^-1 (NonzeroConst) gives f != 0.
    s = PolySolver(VarTable(), declared=["x", "y", "z", "w"])
    s.add_range("x", 0, 255, "rx")
    s.add_range("y", 0, 255, "ry")
    half = (s.p + 1) // 2
    f = [[[half, "*", "x"], "-", "y"], "+", 300]
    s.add_premise([["z", "-", "w"], "*", f], "c")
    s.propagate()
    ((e, _, entry),) = s._nonzero
    assert rules(s, entry) == ("NonzeroMul", ["NonzeroConst", "NonzeroInterval"])
    const, scaled = s.log[entry].premises
    assert s.log[const].fact == NonZero(((((), half),)))
    (interval,) = s.log[scaled].premises
    assert s.log[interval].fact.L == 90 and s.log[interval].fact.H == 855
    assert s.log[entry].fact == NonZero(P.freeze(e)) and not s.log.holes(entry)


def test_accept_by_nowrap_has_no_hole_and_checkable_data():
    # x + y^2 = 0 with x, y in [0, 100]: as integers 0 <= x + y^2 <= 10,100 < p,
    # so x = 0 and y = 0 (NoWrap). Rule S' would pin them; with it off, the
    # caller's x = 0, or y = 0, is accepted by NoWrap instead (one at a
    # time: once one is 0, rule D pins the other).
    for name, t in (("x", 0), ("y", 1)):
        s = PolySolver(VarTable(), declared=["x", "y"], nowrap_pins=False)
        s.add_range("x", 0, 100, "rx")
        s.add_range("y", 0, 100, "ry")
        s.add_premise(["x", "+", ["y", "*", "y"]], "c")
        x, y = s.table.var("x"), s.table.var("y")
        (v,) = s.add_solved_all([(name, 0, f"h:{name}")])
        assert v.rule == "nowrap-split"
        entry = s._solved_entry[s.table.var(name)]
        assert not s.log.holes(entry)
        (nowrap,) = (j for j in s.log.reach(entry) if s.log[j].rule == "NoWrap")
        n = s.log[nowrap]
        # e = 1 * x + 1 * y^2, G = 1, and T is x (0) or y (1).
        assert n.data == {"c": (1,), "d": (1,), "T": t, "G": Polynomial((((), 1),)), "bound": 10_100}
        premise, range_x, interval_y = n.premises
        assert s.log[premise].rule == "Input"
        assert s.log[range_x].fact == Range(((((x, 1),), 1),), 0, 100)
        assert rules(s, interval_y) == ("Interval", ["Meet"])
        assert s.log[interval_y].premises == (s._domains[y].range_entry,)
        iv = s.log[interval_y].fact
        assert iv == IntRange(((((y, 1),), 1),), 0, 100)
        # The bound, from the premises: c * hi + d * max(L^2, H^2) < p.
        assert 1 * s.log[range_x].fact.hi + 1 * max(iv.L**2, iv.H**2) == n.data["bound"] < s.p
        assert s.log[entry].fact == EqZero(P.freeze(P.var_poly(s.table.var(name))))


def test_answers_by_nowrap_and_by_sum_have_proofs():
    # Rule S answers x = 0 from x + y^2 = 0; rule L answers g * (a + b) from
    # g * a = 0 and g * b = 0, by SumSplit.
    s = PolySolver(VarTable(), declared=["x", "y", "g", "a", "b"], nowrap_pins=False)
    s.add_range("x", 0, 100, "rx")
    s.add_range("y", 0, 100, "ry")
    s.add_premise(["x", "+", ["y", "*", "y"]], "c")
    s.add_premise(["g", "*", "a"], "ga")
    s.add_premise(["g", "*", "b"], "gb")
    by_s = s.implies([3, "*", "x"])
    by_l = s.implies(["g", "*", ["a", "-", "b"]])
    assert (by_s.rule, by_l.rule) == ("nowrap-split", "sum")
    for v in (by_s, by_l):
        assert not s.log.holes(s.proof_of(v))
    assert "NoWrap" in reached(s, s.proof_of(by_s))
    split = [j for j in s.log.reach(s.proof_of(by_l)) if s.log[j].rule == "SumSplit"]
    assert len(split) == 1 and len(s.log[split[0]].premises) == 2


def test_an_index_entry_is_read_under_the_solved_equations():
    # f + 256 - a enters the index; then a - 5 = 0 pins a. The query c - f
    # from (c - f)(f + 251) = 0 cancels f + 251, which is the index entry
    # read under a := 5: a Rewrite of it by a's equation.
    s = PolySolver(VarTable(), declared=["a", "b", "c", "f"])
    s.add_range("a", 0, 255, "ra")
    s.add_range("f", 0, 255, "rf")
    s.add_premise([["b", "-", "f"], "*", [["f", "+", 256], "-", "a"]], "c1")
    s.propagate()
    ((_, _, indexed),) = s._nonzero
    s.add_premise(["a", "-", 5], "pin")
    s.add_premise([["c", "-", "f"], "*", ["f", "+", 251]], "c2")
    s.propagate()
    v = s.implies(["c", "-", "f"])
    assert v.rule == "nonzero-factor"
    proof = s.proof_of(v)
    assert not s.log.holes(proof)
    (cancel,) = (j for j in s.log.reach(proof) if s.log[j].rule == "Cancel")
    nonzero = s.log[s.log[cancel].premises[1]]
    assert nonzero.rule == "Rewrite" and nonzero.premises == (s._solved_entry[s.table.var("a")], indexed)
    assert nonzero.fact == NonZero(P.freeze({((s.table.var("f"), 1),): 1, (): 251}))


def var(s, name):
    return P.freeze(P.var_poly(s.table.var(name)))


def poly(s, terms: dict, c0: int = 0):
    """The frozen polynomial c0 + sum c * name over ``terms`` ({name: c})."""
    e = {((s.table.var(n), 1),): c % s.p for n, c in terms.items()}
    if c0 % s.p:
        e[()] = c0 % s.p
    return P.freeze(e)


def int_bound(s, name):
    """The IntBound step x's range entry meets: (its entry, N(e) = 0's entry, the rest's Interval entry)."""
    met = s.log[s._domains[s.table.var(name)].range_entry]
    assert met.rule == "Meet"
    bound = met.premises[1]
    assert s.log[bound].rule == "IntBound" and s.log[bound].data["x"].v == s.table.var(name)
    exact, rest = s.log[bound].premises
    assert rules(s, exact) == ("ExactZero", [s.log[s.log[exact].premises[0]].rule, "Interval"])
    assert s.log[rest].rule == "Interval"
    return bound, exact, rest


def test_a_sum_narrows_by_exact_zero_and_int_bound():
    # A7's example: x + 2y - 5 = 0 with x in [0, 3] and y in [0, 255]. Interval
    # and ExactZero give N(x + 2y - 5) = 0. For y, the rest x - 5 lies in
    # [-5, -2], so y is in [1, 2]; then, read again, for x the rest 2y - 5
    # lies in [-3, -1], so x is in [1, 3].
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_range("x", 0, 3, "rx")
    s.add_range("y", 0, 255, "ry")
    s.add_premise([["x", "+", [2, "*", "y"]], "-", 5], "c")
    s.propagate()
    e = poly(s, {"x": 1, "y": 2}, -5)
    bound, exact, rest = int_bound(s, "y")
    assert s.log[bound].fact == Range(var(s, "y"), 1, 2) and s.log[bound].data["w"] == 2
    assert s.log[exact].fact == IntRange(e, 0, 0)
    assert s.log[s.log[exact].premises[1]].fact == IntRange(e, -5, 508)
    assert s.log[rest].fact == IntRange(poly(s, {"x": 1}, -5), -5, -2)
    bound, exact, rest = int_bound(s, "x")
    assert s.log[bound].fact == Range(var(s, "x"), 1, 3) and s.log[bound].data["w"] == 1
    assert s.log[s.log[exact].premises[1]].fact == IntRange(e, -3, 2)  # y is in [1, 2] now
    assert s.log[rest].fact == IntRange(poly(s, {"y": 2}, -5), -3, -1)
    for name in "xy":
        assert not s.log.holes(s._domains[s.table.var(name)].range_entry)


def test_a_negative_coefficient_bounds_through_match_by_minus_one():
    # A7's example: x - 2y + 3 = 0 with x in [0, 5] and y in [0, 255]. y's
    # weight is negative, so Match by -1 gives -x + 2y - 3 = 0, whose integer
    # range [-8, 507] gives N = 0 by ExactZero. For y, the rest -x - 3 lies in
    # [-8, -3], so y is in [2, 4].
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_range("x", 0, 5, "rx")
    s.add_range("y", 0, 255, "ry")
    s.add_premise([["x", "-", [2, "*", "y"]], "+", 3], "c")
    s.propagate()
    minus_e = poly(s, {"x": -1, "y": 2}, -3)
    bound, exact, rest = int_bound(s, "y")
    assert s.log[bound].fact == Range(var(s, "y"), 2, 4) and s.log[bound].data["w"] == 2
    match = s.log[s.log[exact].premises[0]]
    assert match.rule == "Match" and match.data == {"c": s.p - 1} and match.fact == EqZero(minus_e)
    assert s.log[s.log[exact].premises[1]].fact == IntRange(minus_e, -8, 507)
    assert s.log[rest].fact == IntRange(poly(s, {"x": -1}, -3), -8, -3)
    assert not s.log.holes(s._domains[s.table.var("y")].range_entry)


def test_transfer_moves_a_range_by_int_bound():
    # A7's example of moving a range: x in [0, 255] and x + y - 300 = 0, with y
    # unranged, once x := 300 - y is accepted. Interval over x's range and
    # FullRange for y gives [-300, p - 46], ExactZero N = 0, and for y the
    # rest x - 300 lies in [-300, -45]: y in [45, 300], met with FullRange.
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_range("x", 0, 255, "rx")
    s.add_premise([["x", "+", "y"], "-", 300], "c")
    s.add_solved_all([("x", [300, "-", "y"], "h:x")])
    x, y = s.table.var("x"), s.table.var("y")
    d = s._domains[y]
    assert (d.lo, d.hi) == (45, 300)
    assert rules(s, d.range_entry) == ("Meet", ["FullRange", "IntBound"])
    bound, exact, rest = int_bound(s, "y")
    e = poly(s, {"x": 1, "y": 1}, -300)
    assert s.log[exact].premises[0] == s._solved_entry[x]
    interval = s.log[s.log[exact].premises[1]]
    assert interval.fact == IntRange(e, -300, s.p - 46)
    assert [s.log[j].rule for j in interval.premises] == ["Meet", "FullRange"]
    assert s.log[rest].fact == IntRange(poly(s, {"x": 1}, -300), -300, -45)
    assert s.log[bound].data["w"] == 1 and not s.log.holes(d.range_entry)


def test_transfer_with_a_shift_matches_by_minus_one():
    # x in [10, 255] and x := y + 3: x - (y + 3) has y's weight -1, so Match by
    # -1 gives -x + y + 3 = 0, in [-252, p - 8], and y is in [7, 252].
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_range("x", 10, 255, "rx")
    s.add_premise(["x", "-", ["y", "+", 3]], "c")
    s.add_solved_all([("x", ["y", "+", 3], "h:x")])
    d = s._domains[s.table.var("y")]
    assert (d.lo, d.hi) == (7, 252)
    bound, exact, rest = int_bound(s, "y")
    match = s.log[s.log[exact].premises[0]]
    assert match.rule == "Match" and match.data == {"c": s.p - 1}
    assert match.premises == (s._solved_entry[s.table.var("x")],)
    assert s.log[s.log[exact].premises[1]].fact == IntRange(poly(s, {"x": -1, "y": 1}, 3), -252, s.p - 8)
    assert s.log[rest].fact == IntRange(poly(s, {"x": -1}, 3), -252, -7)
    assert not s.log.holes(d.range_entry)


def test_a_nowrap_pin_is_nowrap_then_roots():
    # x + (y - 3)^2 = 0 with x, y in [0, 100]: as integers the sum is at most
    # 100 + 97^2 < p, so NoWrap (G = 1) gives x = 0 and y - 3 = 0, and Roots
    # the sets {0} and {3}. Both NoWraps read the same premises.
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_range("x", 0, 100, "rx")
    s.add_range("y", 0, 100, "ry")
    s.add_premise(["x", "+", [["y", "-", 3], "*", ["y", "-", 3]]], "c")
    s.propagate()
    nowraps = []
    for name, value, factor in (("x", 0, (1, 0)), ("y", 3, (1, s.p - 3))):
        d = s._domains[s.table.var(name)]
        assert d.values == {value}
        assert rules(s, d.set_entry) == ("Filter", ["Roots", "Meet"])
        roots = s.log[s.log[d.set_entry].premises[0]]
        assert roots.data == {"c": 1, "factors": (factor,)} and roots.fact == InSet(var(s, name), {value})
        assert rules(s, roots.premises[0])[0] == "NoWrap"
        nowraps.append(s.log[roots.premises[0]])
        assert not s.log.holes(d.set_entry)
    nx, ny = nowraps
    assert nx.premises == ny.premises and (nx.data["T"], ny.data["T"]) == (0, 1)
    assert nx.fact == EqZero(var(s, "x")) and ny.fact == EqZero(poly(s, {"y": 1}, -3))
    assert nx.data["G"] == Polynomial((((), 1),)) and nx.data["bound"] == 100 + 97 * 97
    key, range_x, interval_y = nx.premises
    assert s.log[range_x].fact == Range(var(s, "x"), 0, 100)
    assert s.log[interval_y].fact == IntRange(poly(s, {"y": 1}, -3), -3, 97)


def test_the_open_end_is_match_interval_reduce_rewrite():
    # The caller's v - 1 in [0, 255] is r - (v - 1) = 0 with r in [0, 255].
    # Match gives v - (r + 1) = 0, Interval 1 <= N(r + 1) <= 256, Reduce
    # (j = 0) r + 1 in [1, 256], and Rewrite moves it onto v, which had no
    # range: Meet with FullRange.
    s = PolySolver(VarTable(), declared=["v"])
    name = s.add_range_of(["v", "-", 1], 0, 255, "lookup")
    s.propagate()
    v = s.table.var("v")
    d = s._domains[v]
    assert (d.lo, d.hi) == (1, 256)
    assert rules(s, d.range_entry) == ("Meet", ["FullRange", "Rewrite"])
    moved = s.log[s.log[d.range_entry].premises[1]]
    assert moved.data["x"].v == v and moved.fact == Range(var(s, "v"), 1, 256)
    eq, reduced = moved.premises
    assert s.log[eq].fact == EqZero(poly(s, {"v": 1, name: -1}, -1))
    assert rules(s, reduced) == ("Reduce", ["Interval"]) and s.log[reduced].data == {"j": 0}
    assert s.log[reduced].fact == Range(poly(s, {name: 1}, 1), 1, 256)
    assert {s.log[j].rule for j in s.log.leaves(d.range_entry)} == {"Input", "Name"}


def test_the_open_end_below_zero_reduces_by_minus_one():
    # v + 300 in [0, 255]: v = r - 300 has the integer range [-300, -45], which
    # lies in [-p, 0): Reduce with j = -1 gives v in [p - 300, p - 45].
    s = PolySolver(VarTable(), declared=["v"])
    s.add_range_of(["v", "+", 300], 0, 255, "lookup")
    s.propagate()
    d = s._domains[s.table.var("v")]
    assert (d.lo, d.hi) == (s.p - 300, s.p - 45)
    moved = s.log[d.range_entry].premises[1]
    reduced = s.log[s.log[moved].premises[1]]
    assert reduced.rule == "Reduce" and reduced.data == {"j": -1}
    assert s.log[reduced.premises[0]].fact.L == -300 and s.log[reduced.premises[0]].fact.H == -45
    assert not s.log.holes(d.range_entry)


def test_one_hot_sum_weakens_a_member_range_narrower_than_0_1():
    # A group re-read while a member is in {0} but not substituted yet (a
    # rule narrowed it earlier in the same reading): OneHotSum reads
    # 0 <= c <= 1, which Weaken gives from c's range [0, 0].
    s = PolySolver(VarTable(), declared=["a", "b", "c"])
    for n in "abc":
        s.add_range(n, 0, 1, f"r_{n}")
    s.add_premise([[["a", "+", "b"], "+", "c"], "-", 1], "sum")
    s.propagate()
    a, b, c = (s.table.var(n) for n in "abc")
    (g,) = s._group_entry
    s._narrow_domain(c, 0, 0, ["c is 0"], frozenset({0}))
    del s._group_entry[g]  # as when the group's members have changed
    entry = s._onehot_entry(g, (a, b, c))
    assert s.log[entry].fact == OneHot((a, b, c))
    weakened = s.log[entry].premises[3]
    assert rules(s, weakened) == ("Weaken", ["Hull"]) and s.log[weakened].fact == Range(var(s, "c"), 0, 1)


def test_a_group_term_narrows_by_interval_group_and_int_bound_group():
    # A7's example: onehot(l0, l1, l2, l3), and 8 l1 + 16 l2 + 24 l3 + b - 31 = 0
    # with b in [0, 7]. Interval of b - 31 is [-31, -24], and IntervalGroup
    # adds the weights 0, 8, 16, 24: N(e) is in [-31, 0], so ExactZero gives
    # N(e) = 0. The member that is 1 has its weight in [24, 31], so
    # IntBoundGroup gives l0, l1, l2 in {0}, and OneHotLast l3 in {1}. For b,
    # the rest's range [-31, -7] (Interval, IntervalGroup) gives b in [7, 31]
    # by IntBound.
    names = ["l0", "l1", "l2", "l3"]
    s = PolySolver(VarTable(), declared=[*names, "b"])
    for n in names:
        s.add_range(n, 0, 1, f"r_{n}")
    s.add_range("b", 0, 7, "rb")
    s.add_premise([[["l0", "+", "l1"], "+", "l2"], "+", ["l3", "-", 1]], "group")
    s.add_premise([[[[8, "*", "l1"], "+", [16, "*", "l2"]], "+", [24, "*", "l3"]], "+", ["b", "-", 31]], "c")
    s.propagate()
    ls = [s.table.var(n) for n in names]
    e = poly(s, {"l1": 8, "l2": 16, "l3": 24, "b": 1}, -31)
    bounds = []
    for x in ls[:3]:
        d = s._domains[x]
        assert d.values == {0} and rules(s, d.set_entry) == ("Filter", ["IntBoundGroup", "Meet"])
        bounds.append(s.log[d.set_entry].premises[0])
    bound = s.log[bounds[0]]
    exact, rest, onehot = bound.premises
    assert s.log[onehot].fact == OneHot(tuple(ls)) and s.log[onehot].rule == "OneHotSum"
    assert bound.data == {"w": (0, 8, 16, 24)} and all(s.log[j].premises == bound.premises for j in bounds)
    assert rules(s, exact) == ("ExactZero", ["Match", "IntervalGroup"])
    scaled = s.log[s.log[exact].premises[0]]
    assert scaled.data == {"c": 8} and scaled.fact == EqZero(e)  # the key is l1 + 2 l2 + 3 l3 + b/8 - 31/8
    whole = s.log[s.log[exact].premises[1]]
    assert whole.fact == IntRange(e, -31, 0) and whole.data == {"w": (0, 8, 16, 24)}
    assert s.log[whole.premises[0]].fact == IntRange(poly(s, {"b": 1}, -31), -31, -24)
    assert s.log[rest].rule == "Interval" and s.log[rest].fact == IntRange(poly(s, {"b": 1}, -31), -31, -24)
    d = s._domains[ls[3]]
    assert d.values == {1} and rules(s, d.set_entry) == ("Filter", ["OneHotLast", "Meet"])
    assert s.log[s.log[d.set_entry].premises[0]].premises == (onehot, *bounds)
    # b's range [7, 7], from IntBound on the rest 8 l1 + 16 l2 + 24 l3 - 31.
    (int_bound,) = (j for j in s.log.reach(s._solved_entry[s.table.var("b")]) if s.log[j].rule == "IntBound")
    rest_b = s.log[s.log[int_bound].premises[1]]
    assert rest_b.rule == "IntervalGroup" and rest_b.fact == IntRange(poly(s, {"l1": 8, "l2": 16, "l3": 24}, -31), -31, -7)
    assert s.log[int_bound].fact == Range(var(s, "b"), 7, 31)
    for x in [*ls, s.table.var("b")]:
        assert not s.log.holes(s._solved_entry[x])


def test_the_open_end_reads_a_group_by_interval_group():
    # v - 8 l1 - 16 l2 - 24 l3 in [0, 7], with onehot(l0, ..., l3): r is that
    # name, in [0, 7], and v = r + 8 l1 + 16 l2 + 24 l3. Interval gives r in
    # [0, 7], IntervalGroup adds the weights 0..24: t in [0, 31], and so is v
    # (Reduce, Rewrite). Without the group, t would be in [0, 55].
    names = ["l0", "l1", "l2", "l3"]
    s = PolySolver(VarTable(), declared=[*names, "v"])
    for n in names:
        s.add_range(n, 0, 1, f"r_{n}")
    s.add_premise([[["l0", "+", "l1"], "+", "l2"], "+", ["l3", "-", 1]], "group")
    s.propagate()
    weighted = [[[8, "*", "l1"], "+", [16, "*", "l2"]], "+", [24, "*", "l3"]]
    name = s.add_range_of(["v", "-", weighted], 0, 7, "lookup")
    s.propagate()
    d = s._domains[s.table.var("v")]
    assert (d.lo, d.hi) == (0, 31)
    moved = s.log[s.log[d.range_entry].premises[1]]
    _, reduced = moved.premises
    assert rules(s, reduced) == ("Reduce", ["IntervalGroup"])
    grouped = s.log[s.log[reduced].premises[0]]
    assert grouped.fact == IntRange(poly(s, {name: 1, "l1": 8, "l2": 16, "l3": 24}), 0, 31)
    assert s.log[grouped.premises[0]].fact == IntRange(poly(s, {name: 1}), 0, 7)
    assert s.log[grouped.premises[1]].rule == "OneHotSum"
    assert not s.log.holes(d.range_entry)


def test_a_sum_of_zero_pins_by_nowrap_and_roots():
    # a + b = 0 with a, b in [0, 1]: as integers a + b is in [0, 2], so NoWrap
    # (G = 1) gives a = 0 and b = 0, and Roots the sets {0}.
    s = PolySolver(VarTable(), declared=["a", "b"], integer_bounds=False, nowrap_pins=False)
    for n in "ab":
        s.add_range(n, 0, 1, f"r_{n}")
    s.add_premise(["a", "+", "b"], "c")
    s.propagate()
    for t, n in enumerate("ab"):
        pin = s._solved_entry[s.table.var(n)]
        filtered = s.log[pin].premises[0]
        roots = s.log[s.log[filtered].premises[0]]
        assert roots.rule == "Roots" and roots.fact == InSet(var(s, n), {0})
        nowrap = s.log[roots.premises[0]]
        assert nowrap.rule == "NoWrap" and nowrap.data["T"] == t and nowrap.data["bound"] == 2
        assert not s.log.holes(pin)


def test_cancel_then_roots_in_a_fork():
    # x y = 0, in the fork that assumes y != 0: Cancel by the Assume leaf
    # gives x = 0, and Roots x in {0}.
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_premise(["x", "*", "y"], "c")
    y = s.table.var("y")
    fork = s._assuming(P.var_poly(y), {y}, "assume y != 0", nonzero=True)
    d = fork._domains[s.table.var("x")]
    assert d.values == {0} and rules(fork, d.set_entry) == ("Filter", ["Roots", "FullRange"])
    roots = fork.log[d.set_entry].premises[0]
    assert rules(fork, roots) == ("Roots", ["Cancel"]) and fork.log[roots].data == {"c": 1, "factors": ((1, 0),)}
    cancel = fork.log[roots].premises[0]
    assert rules(fork, cancel) == ("Cancel", ["Input", "Assume"])
    assert fork.log[cancel].fact == EqZero(var(s, "x"))


def test_cancel_by_each_nonzero_factor_then_roots_in_a_fork():
    # 2 x y (z + 1) = 0 with z in [0, 5], in the fork that assumes y != 0: y is
    # in the index (the Assume leaf), and z + 1 is in [1, 6] (Interval,
    # NonzeroInterval). Cancel by each, the last first, leaves 2 x = 0, and
    # Roots (c = 2) gives x in {0}.
    s = PolySolver(VarTable(), declared=["x", "y", "z"], nonzero_factors=False)
    s.add_range("z", 0, 5, "rz")
    s.add_premise([[[2, "*", "x"], "*", "y"], "*", ["z", "+", 1]], "c")
    s.propagate()
    y = s.table.var("y")
    fork = s._assuming(P.var_poly(y), {y}, "assume y != 0", nonzero=True)
    x = s.table.var("x")
    d = fork._domains[x]
    assert d.values == {0} and rules(fork, d.set_entry) == ("Filter", ["Roots", "FullRange"])
    roots = fork.log[fork.log[d.set_entry].premises[0]]
    assert roots.data == {"c": 2, "factors": ((1, 0),)}
    by_y = fork.log[roots.premises[0]]
    assert by_y.rule == "Cancel" and fork.log[by_y.premises[1]].rule == "Assume"
    by_z = by_y.premises[0]
    assert rules(fork, by_z) == ("Cancel", ["Input", "NonzeroInterval"])
    assert fork.log[fork.log[by_z].premises[1]].fact == NonZero(poly(fork, {"z": 1}, 1))
    assert not fork.log.holes(d.set_entry)


def test_nonzero_excludes_the_low_end_of_a_range():
    # A3's example: x != 0 and x in [0, 255] give x in [1, 255] (ExcludeLow).
    s = PolySolver(VarTable(), declared=["x"])
    s.add_range("x", 0, 255, "rx")
    x = s.table.var("x")
    fork = s._assuming(P.var_poly(x), {x}, "assume x != 0", nonzero=True)
    d = fork._domains[x]
    assert (d.lo, d.hi) == (1, 255) and rules(fork, d.range_entry) == ("Meet", ["Meet", "ExcludeLow"])
    excluded = fork.log[d.range_entry].premises[1]
    assert rules(fork, excluded) == ("ExcludeLow", ["Assume", "Meet"])
    assert fork.log[excluded].fact == Range(var(s, "x"), 1, 255)


def test_a_scaled_nonzero_excludes_through_nonzero_mul():
    # 2x - 4 != 0 with x in [0, 2]: NonzeroMul by 2^-1 (NonzeroConst) gives
    # x - 2 != 0, and ExcludeHigh x in [0, 1]. With x's set {0, 1, 2}
    # instead, ExcludeRoot gives {0, 1}.
    for values in (None, {0, 1, 2}):
        s = PolySolver(VarTable(), declared=["x"])
        x = s.table.var("x")
        if values is None:
            s.add_range("x", 0, 2, "rx")
        else:
            s.add_premise([["x", "*", ["x", "-", 1]], "*", ["x", "-", 2]], "c")
        e = {((x, 1),): 2, (): s.p - 4}
        fork = s._assuming(e, {x}, "assume 2x - 4 != 0", nonzero=True)
        d = fork._domains[x]
        assert (d.lo, d.hi) == (0, 1)
        if values is None:
            excluded = fork.log[d.range_entry].premises[1]
            assert rules(fork, excluded) == ("ExcludeHigh", ["NonzeroMul", "Meet"])
        else:
            assert d.values == {0, 1}
            met = fork.log[d.set_entry].premises[0]
            assert rules(fork, met)[0] == "MeetSet"
            excluded = fork.log[met].premises[1]
            assert rules(fork, excluded) == ("ExcludeRoot", ["NonzeroMul", "Filter"])
            assert fork.log[excluded].fact == InSet(var(s, "x"), {0, 1})
        scaled = fork.log[fork.log[excluded].premises[0]]
        assert scaled.fact == NonZero(poly(s, {"x": 1}, -2))
        assert [fork.log[j].rule for j in scaled.premises] == ["NonzeroConst", "Assume"]
        assert not fork.log.holes(excluded)


ONE = (((), 1),)  # the constant 1, frozen


def test_a_gate_opens_by_rewriting_one_nonzero():
    # A3's example: m != 0 => v - 1 in [0, 255] and m - 1 = 0, with m not
    # pinned (constants off). The cheap check proves m - 1 = 0 (rule N);
    # Match states it as y - t = 0 with y = m, Rewrite with it turns 1 != 0
    # (NonzeroConst) into m != 0, and OpenGate gives v - 1 in [0, 255]. v - 1
    # is not a variable: Name gives r - (v - 1) = 0, and r in [0, 255] by
    # Rewrite with that Name leaf.
    s = PolySolver(VarTable(), declared=["m", "v"], constants=False)
    s.add_gated_range("m", ["v", "-", 1], 0, 255, "g")
    s.add_premise(["m", "-", 1], "on")
    s.propagate()
    m, r = s.table.var("m"), s.table.var("#gated:g")
    assert s.gated_ranges_opened == 1 and m not in s._solved
    d = s._domains[r]
    assert (d.lo, d.hi) == (0, 255)
    assert rules(s, d.range_entry) == ("Rewrite", ["Name", "OpenGate"])
    assert s.log[d.range_entry].data["x"].v == r
    named, opened = s.log[d.range_entry].premises
    assert s.log[named].fact == EqZero(Written(["#gated:g", "-", ["v", "-", 1]]))
    assert rules(s, opened) == ("OpenGate", ["Input", "Rewrite"])
    assert s.log[opened].fact == Range(poly(s, {"v": 1}, -1), 0, 255)
    gate, nonzero = s.log[opened].premises
    assert gate == s._gated[0].entry
    assert rules(s, nonzero) == ("Rewrite", ["Match", "NonzeroConst"])
    assert s.log[nonzero].fact == NonZero(var(s, "m")) and s.log[nonzero].data["x"].v == m
    match, one = (s.log[j] for j in s.log[nonzero].premises)
    assert match.fact == EqZero(poly(s, {"m": 1}, -1)) and match.data == {"c": 1}
    assert one.fact == NonZero(ONE)
    assert {s.log[j].rule for j in s.log.leaves(d.range_entry)} == {"Input", "Name"}


def test_a_gate_on_a_variable_opens_into_its_range():
    # Narrow's OpenGate item: from m1 + m2 - 1 = 0, Match gives
    # m1 - (1 - m2) = 0 and Rewrite gives m1 + m2 != 0, so the gate
    # m1 + m2 != 0 => x in [0, 255] gives x in [0, 255], met with FullRange.
    s = PolySolver(VarTable(), declared=["m1", "m2", "x"])
    s.add_gated_range(["m1", "+", "m2"], "x", 0, 255, "g")
    s.add_premise([["m1", "+", "m2"], "-", 1], "sum")
    s.propagate()
    d = s._domains[s.table.var("x")]
    assert (d.lo, d.hi) == (0, 255)
    assert rules(s, d.range_entry) == ("Meet", ["FullRange", "OpenGate"])
    opened = s.log[d.range_entry].premises[1]
    assert s.log[opened].fact == Range(var(s, "x"), 0, 255)
    nonzero = s.log[s.log[opened].premises[1]]
    assert nonzero.fact == NonZero(poly(s, {"m1": 1, "m2": 1})) and nonzero.data["x"].v == s.table.var("m1")
    match = s.log[nonzero.premises[0]]
    assert match.rule == "Match" and match.fact == EqZero(poly(s, {"m1": 1, "m2": 1}, -1))
    assert not s.log.holes(d.range_entry) and not s._name_premise


def test_name_a_gated_expression_once_the_gate_reads_one():
    # B2's first Name example: m != 0 => v - 1 in [0, 255], once m is
    # replaced by 1, gives r - v + 1 = 0 and r in [0, 255]. The gate reads
    # 1 != 0 => v - 1 in [0, 255] by Rewrite with m - 1 = 0 (S[x := t] on
    # gates), 1 != 0 is NonzeroConst, and OpenGate gives v - 1 in [0, 255].
    s = PolySolver(VarTable(), declared=["m", "v"])
    s.add_gated_range("m", ["v", "-", 1], 0, 255, "g")
    s.add_premise(["m", "-", 1], "on")
    s.propagate()
    d = s._domains[s.table.var("#gated:g")]
    assert (d.lo, d.hi) == (0, 255)
    assert rules(s, d.range_entry) == ("Rewrite", ["Name", "OpenGate"])
    named, opened = s.log[d.range_entry].premises
    assert s.log[named].fact == EqZero(Written(["#gated:g", "-", ["v", "-", 1]]))
    assert rules(s, opened) == ("OpenGate", ["Rewrite", "NonzeroConst"])
    gate = s.log[s.log[opened].premises[0]]
    assert gate.fact == Gated(ONE, poly(s, {"v": 1}, -1), 0, 255)
    assert gate.premises == (s._solved_entry[s.table.var("m")], s._gated[0].entry)
    assert not s.log.holes(d.range_entry)


def test_name_an_affine_value_carries_the_range():
    # B2's second Name example: x in [0, 255] and x := a + 256b give
    # r - a - 256b = 0 and r in [0, 255]: Rewrite with x - (a + 256b) = 0
    # turns x's range into a + 256b in [0, 255], and Rewrite with r's Name
    # leaf turns that into r in [0, 255].
    s = PolySolver(VarTable(), declared=["x", "a", "b"])
    s.add_range("x", 0, 255, "rx")
    t = ["a", "+", [256, "*", "b"]]
    s.add_premise(["x", "-", t], "c")
    s.add_solved_all([("x", t, "h:x")])
    x, r = s.table.var("x"), s.table.var("#carried:x")
    d = s._domains[r]
    assert (d.lo, d.hi) == (0, 255) and d.values is None
    assert rules(s, d.range_entry) == ("Rewrite", ["Name", "Rewrite"])
    assert s.log[d.range_entry].data["x"].v == r
    named, on_t = s.log[d.range_entry].premises
    assert s.log[named].fact == EqZero(poly(s, {"#carried:x": 1, "a": -1, "b": -256}))
    assert s.log[on_t].fact == Range(poly(s, {"a": 1, "b": 256}), 0, 255)
    assert s.log[on_t].premises == (s._solved_entry[x], s._domains[x].range_entry)
    assert not s.log.holes(d.range_entry)


def test_one_expression_gets_one_name():
    # The caller's v - 1 in [0, 255] names v - 1. A gate on the same v - 1,
    # opened once m is pinned to 1, narrows that name to [0, 15]: Rewrite
    # with its premise r - (v - 1) = 0, then Meet. No second name.
    s = PolySolver(VarTable(), declared=["m", "v"])
    name = s.add_range_of(["v", "-", 1], 0, 255, "lookup")
    s.add_gated_range("m", ["v", "-", 1], 0, 15, "g")
    s.add_premise(["m", "-", 1], "on")
    s.propagate()
    r = s.table.var(name)
    d = s._domains[r]
    assert (d.lo, d.hi) == (0, 15) and list(s._name_premise) == [r]
    assert rules(s, d.range_entry) == ("Meet", ["Rewrite", "Rewrite"])
    moved = s.log[d.range_entry].premises[1]
    assert rules(s, moved) == ("Rewrite", ["Name", "OpenGate"])
    assert s.log[moved].premises[0] == s._premises[s._name_premise[r]].entry
    # x := a + 256b, where a + 256b has a name already: x's range narrows it.
    s = PolySolver(VarTable(), declared=["x", "a", "b"])
    t = ["a", "+", [256, "*", "b"]]
    name = s.add_range_of(t, 0, 1000, "lookup")
    s.add_range("x", 0, 255, "rx")
    s.add_premise(["x", "-", t], "c")
    s.add_solved_all([("x", t, "h:x")])
    d = s._domains[s.table.var(name)]
    assert (d.lo, d.hi) == (0, 255) and len(s._name_premise) == 1
    assert rules(s, d.range_entry) == ("Meet", ["Rewrite", "Rewrite"])
    moved = s.log[d.range_entry].premises[1]
    assert rules(s, moved) == ("Rewrite", ["Name", "Rewrite"])
    assert not s.log.holes(d.range_entry)


def test_a_name_made_in_a_fork_is_not_its_parents():
    # Two sibling forks each accept x := t for another affine t, and then the
    # parent a third: each t gets a name of its own, the forks' with a
    # suffix, so no name stands for two expressions among the parent and
    # its forks (check_names, after every test).
    s = PolySolver(VarTable(), declared=["x", "a", "b", "c"])
    s.add_range("x", 0, 255, "rx")
    x, c = s.table.var("x"), s.table.var("c")
    ts = [["a", "+", [256, "*", "b"]], ["a", "+", [2, "*", "b"]], ["b", "+", [3, "*", "a"]]]
    names = []
    for k, t in enumerate(ts[:2]):
        fork = s._assuming({((c, 1),): 1}, {x}, f"c = 0, {k}")
        fork.add_premise(["x", "-", t], f"p{k}")
        fork.add_solved_all([("x", t, f"h{k}")])
        (r,) = fork._name_premise
        names.append(fork.table.name(r))
    s.add_premise(["x", "-", ts[2]], "p")
    s.add_solved_all([("x", ts[2], "h")])
    names += [s.table.name(r) for r in s._name_premise]
    assert names == ["#carried:x@1", "#carried:x@2", "#carried:x"]


def test_a_gate_on_a_replaced_variable_reads_its_value():
    # The gate m != 0 => x in [0, 15], opened once m is pinned to 1, after x
    # is replaced. x := y: OpenGate on the gate read under both equations
    # gives y in [0, 15]. x := 5: the range is checked, not stored. x :=
    # a + 256b: a + 256b gets the name, its premise written as it reads.
    for value in ("y", 5, ["a", "+", [256, "*", "b"]]):
        s = PolySolver(VarTable(), declared=["m", "x", "y", "a", "b"])
        s.add_gated_range("m", "x", 0, 15, "g")
        s.add_premise(["x", "-", value], "c")
        s.add_solved_all([("x", value, "h:x")])
        s.add_premise(["m", "-", 1], "on")
        s.propagate()
        assert s.gated_ranges_opened == 1
        m, x = s.table.var("m"), s.table.var("x")
        if value == "y":
            d = s._domains[s.table.var("y")]
            assert (d.lo, d.hi) == (0, 15)
            opened = s.log[d.range_entry].premises[1]
            assert rules(s, opened) == ("OpenGate", ["Rewrite", "NonzeroConst"])
            gate = s.log[s.log[opened].premises[0]]
            assert gate.fact == Gated(ONE, var(s, "y"), 0, 15) and gate.premises[0] == s._solved_entry[x]
            assert s.log[gate.premises[1]].premises[0] == s._solved_entry[m]
        elif value == 5:
            assert not s._name_premise and s._domains[x].values == {5}
        else:
            r = s.table.var("#gated:g")
            d = s._domains[r]
            assert (d.lo, d.hi) == (0, 15)
            named = s.log[s.log[d.range_entry].premises[0]]
            assert named.rule == "Name" and s._premises[s._name_premise[r]].expr[0] == "#gated:g"
            assert s.log[s.log[d.range_entry].premises[1]].fact == Range(poly(s, {"a": 1, "b": 256}), 0, 15)
        assert not any(s.log.holes(d.range_entry) for d in s._domains.values())


# ------------------------------------------------------------ rule I, rule U and contradictions


def entries(s, root, rule):
    """The entries of ``rule`` that root's derivation uses, by id."""
    return [j for j in s.log.reach(root) if s.log[j].rule == rule]


def const(s, c):
    return P.freeze(P.const(c, s.p))


def test_split_proves_a8s_example_in_both_forks():
    # A8's example: m := (y = 0 ? 0 : 1) and the goal m y - y = 0, with y
    # open, so rule I splits. Where y = 0 (the fork's Assume leaf, which pins
    # y), CaseZero gives m = 0; where y != 0, CaseNonzero gives m = 1. Each
    # fork proves the goal, and Split over the two, the case y = 0 first,
    # discharges both assumptions: the answer rests only on m's definition,
    # the Case (each fork read it, so a Def leaf for it each).
    s = PolySolver(VarTable(), declared=["y"])
    defs = s.make_defs({"m": Cond("y", 0, 1)})
    q = [["m", "*", "y"], "-", "y"]
    v = s.implies(q, defs)
    assert isinstance(v, Implied) and v.rule == "cond-split" and s.forks == 2
    root = s.proof_of(v)
    split = s.log[root]
    assert split.rule == "Split" and split.fact == EqZero(Written.of(q))
    assert [s.log[j].fact for j in split.premises] == [split.fact, split.fact]
    zero, nonzero = split.data["discharges"]
    assert (s.log[zero].rule, s.log[zero].fact) == ("Assume", EqZero(var(s, "y")))
    assert (s.log[nonzero].rule, s.log[nonzero].fact) == ("Assume", NonZero(var(s, "y")))
    case = CaseDef(s.table.var("m"), var(s, "y"), (), ONE)
    scope = s.log.scope(root)
    assert scope and all(s.log[j].rule == "Def" and s.log[j].fact == case for j in scope)
    for j, leaf, rule in zip(split.premises, (zero, nonzero), ("CaseZero", "CaseNonzero"), strict=True):
        assert leaf in s.log.scope(j) and rule in reached(s, j)
    assert not s.log.holes(root)
    # y = 0 in the first fork: rule N's 0 = 0 read back through y's pin.
    (case_zero,) = entries(s, split.premises[0], "CaseZero")
    assert rules(s, case_zero) == ("CaseZero", ["Def", "Rewrite"])
    assert s.log[case_zero].fact == EqZero(var(s, "m"))
    (case_nonzero,) = entries(s, split.premises[1], "CaseNonzero")
    assert rules(s, case_nonzero) == ("CaseNonzero", ["Def", "Assume"])
    assert s.log[case_nonzero].fact == EqZero(poly(s, {"m": 1}, -1))


def test_a_known_zero_guard_proves_its_branch_by_case_zero():
    # x = 0 is a premise (x is pinned): f := (x = 0 ? 5 : 7) is 5 by CaseZero,
    # from the Case's Def leaf and x = 0, which is 0 = 0 read back by x's pin.
    s = PolySolver(VarTable(), declared=["x"])
    s.add_premise("x", "c")
    s.propagate()
    defs = s.make_defs({"f": Cond("x", 5, 7)})
    v = s.implies(["f", "-", 5], defs)
    root = s.proof_of(v)
    f = s.table.var("f")
    (leaf,) = s.log.scope(root)
    assert s.log[leaf].rule == "Def" and s.log[leaf].fact == CaseDef(f, var(s, "x"), const(s, 5), const(s, 7))
    (case,) = entries(s, root, "CaseZero")
    assert rules(s, case) == ("CaseZero", ["Def", "Rewrite"]) and s.log[case].premises[0] == leaf
    assert s.log[case].fact == EqZero(poly(s, {"f": 1}, -5))
    guard = s.log[s.log[case].premises[1]]
    assert guard.fact == EqZero(var(s, "x")) and [s.log[j].rule for j in guard.premises] == ["Pin", "Zero"]
    assert not s.log.holes(root)


def test_a_constant_guard_proves_its_branch_by_case_nonzero():
    # f := (3 = 0 ? 5 : 7): NonzeroConst gives 3 != 0, and CaseNonzero f - 7 = 0
    # from the Case's Def leaf. No Def leaf says f - 7 = 0: the query never gave it.
    s = PolySolver(VarTable(), declared=["x"])
    defs = s.make_defs({"f": Cond(3, 5, 7)})
    v = s.implies(["f", "-", 7], defs)
    root = s.proof_of(v)
    (case,) = entries(s, root, "CaseNonzero")
    assert rules(s, case) == ("CaseNonzero", ["Def", "NonzeroConst"])
    assert s.log[case].fact == EqZero(poly(s, {"f": 1}, -7))
    defs_used = [s.log[j].fact for j in s.log.leaves(root) if s.log[j].rule == "Def"]
    assert defs_used == [CaseDef(s.table.var("f"), const(s, 3), const(s, 5), const(s, 7))]


def test_an_index_entry_proves_a_guard_nonzero():
    # In a fork that assumes y != 0, f := (y = 0 ? 5 : 7) is 7 by CaseNonzero
    # from the Assume leaf, which is y's entry of the nonzero index.
    s = PolySolver(VarTable(), declared=["y"])
    y = s.table.var("y")
    fork = s._assuming(P.var_poly(y), {y}, "y != 0", nonzero=True)
    v = fork.implies(["f", "-", 7], s.make_defs({"f": Cond("y", 5, 7)}))
    root = fork.proof_of(v)
    (case,) = entries(fork, root, "CaseNonzero")
    assert rules(fork, case) == ("CaseNonzero", ["Def", "Assume"])
    assert {fork.log[j].rule for j in fork.log.scope(root)} == {"Def", "Assume"}


def test_a_nested_case_resolves_one_guard_at_a_time():
    # f := (x = 0 ? (y = 0 ? 1 : 2) : 3), with x = 0 and y = 0: CaseZero on
    # the Def leaf gives f := (y = 0 ? 1 : 2), a Case again, and CaseZero on
    # that gives f - 1 = 0.
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_premise("x", "cx")
    s.add_premise("y", "cy")
    s.propagate()
    v = s.implies(["f", "-", 1], s.make_defs({"f": Cond("x", Cond("y", 1, 2), 3)}))
    root = s.proof_of(v)
    f = s.table.var("f")
    inner, outer = (s.log[j] for j in sorted(entries(s, root, "CaseZero"), reverse=True))
    inner_case = Case(var(s, "y"), const(s, 1), const(s, 2))
    assert s.log[outer.premises[0]].fact == CaseDef(f, var(s, "x"), inner_case, const(s, 3))
    assert outer.fact == CaseDef(f, var(s, "y"), const(s, 1), const(s, 2))
    assert s.log[inner.premises[0]] == outer and inner.fact == EqZero(poly(s, {"f": 1}, -1))


def test_unit_cancel_proves_a6s_example():
    # A6's example: s != 0 (the fork's assumption) and f := 1/s, the Case
    # (s = 0 ? 0 : inv) with inv the inverse atom of s; the goal
    # s (1 - s f) = 0. CaseNonzero gives f - inv = 0, and the goal reads
    # s - s^2 inv = 0, whose key is k = s^2 inv - s. Times s it is
    # s^2 (s inv) - s^2, which is 0 modulo s inv - 1, with the cofactor s^2:
    # q' = 0 by Zero, and UnitCancel gives k = 0.
    t = PolySolver(VarTable(), declared=["s"])
    x = t.table.var("s")
    fork = t._assuming(P.var_poly(x), {x}, "s != 0", nonzero=True)
    q = ["s", "*", [1, "-", ["s", "*", "f"]]]
    v = fork.implies(q, t.make_defs({"f": Quotient(1, "s")}))
    assert isinstance(v, Implied) and v.rule == "unit-cancel"
    root = fork.proof_of(v)
    (inv,) = t._inverse_of
    (unit,) = entries(fork, root, "UnitCancel")
    assert rules(fork, unit) == ("UnitCancel", ["Assume", "Zero"])
    squared = P.freeze({((x, 2),): 1})
    assert fork.log[unit].data == {"inverses": [Variable(inv)], "cofactors": [Polynomial(squared)]}
    assert fork.log[unit].fact == EqZero(P.freeze({tuple(sorted(((inv, 1), (x, 2)))): 1, ((x, 1),): t.p - 1}))
    (case,) = entries(fork, root, "CaseNonzero")
    assert rules(fork, case) == ("CaseNonzero", ["Def", "Assume"])
    inverse = P.freeze(P.var_poly(inv))
    assert fork.log[fork.log[case].premises[0]].fact == CaseDef(t.table.var("f"), var(t, "s"), (), inverse)
    assert fork.log[root].fact == EqZero(Written.of(q))
    assert {fork.log[j].rule for j in fork.log.scope(root)} == {"Def", "Assume"}


def test_unit_cancel_puts_in_a_constant_inverse():
    # d := 2 is accepted, f := n/d: f is n * inv with inv the inverse atom of
    # d, and d reads 2. UnitCancel gives inv - 1/2 = 0 (d != 0 from 2 != 0
    # read back, and 1 - d/2 reads 0), and Rewrite by it carries the goal
    # 2 f - n = 0, which reads 0 once inv is 1/2, back to the goal with inv.
    s = PolySolver(VarTable(), declared=["n", "d"])
    s.add_premise(["d", "-", 2], "c")
    s.propagate()
    defs = s.make_defs({"f": Quotient("n", "d")})
    v = s.implies([[2, "*", "f"], "-", "n"], defs)
    root = s.proof_of(v)
    (unit,) = entries(s, root, "UnitCancel")
    (inv,) = s._inverse_of
    half = pow(2, s.p - 2, s.p)
    assert s.log[unit].fact == EqZero(P.freeze({((inv, 1),): 1, (): s.p - half}))
    assert rules(s, unit) == ("UnitCancel", ["Rewrite", "Rewrite"])
    assert any(s.log[j].data.get("x") == Variable(inv) for j in entries(s, root, "Rewrite"))
    assert not s.log.holes(root)


def test_a_fork_with_no_model_proves_the_goal_by_conflict_and_ex_falso():
    # d = 0 is a premise (d is pinned), and the fork assumes d != 0: read
    # under d's pin, the assumption is 0 != 0, and Zero gives 0 = 0. Conflict
    # gives bottom, and ExFalso the goal, which needs no definition.
    s = PolySolver(VarTable(), declared=["n", "d"])
    s.add_premise("d", "d=0")
    s.propagate()
    d = s.table.var("d")
    fork = s._assuming(P.var_poly(d), {d}, "d != 0", nonzero=True)
    q = ["f", "-", 1]
    v = fork.implies(q, s.make_defs({"f": Quotient("n", "d")}))
    root = fork.proof_of(v)
    assert rules(fork, root) == ("ExFalso", ["Conflict"]) and fork.log[root].fact == EqZero(Written.of(q))
    conflict = fork.log[root].premises[0]
    assert rules(fork, conflict) == ("Conflict", ["Rewrite", "Zero"]) and fork.log[conflict].fact == Bottom()
    (assumed,) = fork.log.scope(root)
    assert fork.log[assumed].rule == "Assume"


def test_a_gate_opens_only_on_the_cheap_check():
    # The cache holds an Implied of m - 1 that the full check gave (a
    # stand-in for rule QC's): it does not open the gate. A premise m - 1 = 0
    # then lets rule N prove it, and the gate opens.
    s = PolySolver(VarTable(), declared=["m", "v"], constants=False)
    m = s.table.var("m")
    s._implied[P.zkey(P.add(P.var_poly(m), P.const(1, s.p), s.p, -1), s.p)] = Implied("qc-split")
    s.add_gated_range("m", ["v", "-", 1], 0, 255, "g")
    s.propagate()
    assert s.gated_ranges_opened == 0
    s.add_premise(["m", "-", 1], "on")
    s.propagate()
    assert s.gated_ranges_opened == 1


# ------------------------------------------------------------ Cases: rules C, H and QC


def cases_of(s, root):
    """The one Cases entry root's derivation uses: (its id, its entry)."""
    (at,) = entries(s, root, "Cases")
    return at, s.log[at]


def case_premises(s, cases):
    """A Cases entry's premises split as the rule lists them: constraints, sets, cases."""
    n, m = len(cases.data["vars"]), len(cases.data["cases"])
    k = len(cases.premises) - n - m
    return cases.premises[:k], cases.premises[k : k + n], cases.premises[k + n :]


def minus(s, name, c):
    """The frozen polynomial name - c."""
    return poly(s, {name: 1}, -c)


def mul3(name):
    """name (name - 1) (name - 2): name in {0, 1, 2}."""
    return [[name, "*", [name, "-", 1]], "*", [name, "-", 2]]


def test_cases_pins_a8s_first_example():
    # A8: x, y in {0, 1, 2} and x y - 4 = 0 have the one case (2, 2). The
    # rejected equation x = z starts rule C, which pins x and y: each pin is
    # Cases over that case, whose premise is Roots of its Assume leaf
    # x - 2 = 0, and Narrow's set line (MeetSet, Filter, Hull) stores it.
    s = PolySolver(VarTable(), declared=["x", "y", "z"])
    for name in ("x", "y"):
        s.add_premise(mul3(name), f"set:{name}")
    s.add_premise([["x", "*", "y"], "-", 4], "xy")
    s.propagate()
    s.add_solved_all([("x", "z", "hint")])
    assert s.case_splits == 1
    x, y = s.table.var("x"), s.table.var("y")
    pin = s._solved_entry[x]
    assert rules(s, pin) == ("Pin", ["Filter"])
    assert rules(s, s.log[pin].premises[0]) == ("Filter", ["MeetSet", "Hull"])
    at, cases = cases_of(s, pin)
    assert cases.fact == InSet(var(s, "x"), frozenset({2}))
    assert cases.data["vars"] == [Variable(x), Variable(y)] and cases.data["cases"] == [[2, 2]]
    cons, sets, (case,) = case_premises(s, cases)
    assert [s.log[j].fact for j in cons] == [EqZero(P.freeze({((x, 1), (y, 1)): 1, (): s.p - 4}))]
    assert [s.log[j].fact for j in sets] == [InSet(var(s, n), frozenset({0, 1, 2})) for n in ("x", "y")]
    (leaves,) = cases.data["discharges"]
    assert [s.log[j].fact for j in leaves] == [EqZero(minus(s, "x", 2)), EqZero(minus(s, "y", 2))]
    assert rules(s, case) == ("Roots", ["Assume"]) and s.log[case].premises == (leaves[0],)
    assert s.log.scope(case) == {leaves[0]} and not s.log.scope(at) and not s.log.holes(pin)


def test_cases_proves_a8s_second_example():
    # A8: f0, ..., f3 in {0, 1, 2} with f0 + f1 + f2 + f3/2 - 1 = 0 have four
    # cases, one flag nonzero in each; rule QC proves the products' sum is 0
    # in each. Its constraints are the alignment and the flags' own sets (a
    # premise over one variable of the group is checked too). In each case
    # the sum with the case's values put in is 0: Zero, then one Rewrite per
    # flag by the case's Assume leaf writes the flag back.
    s = alignment()
    v = s.implies(PRODUCTS)
    root = s.proof_of(v)
    at, cases = cases_of(s, root)
    fs = [s.table.var(f) for f in ("f0", "f1", "f2", "f3")]
    assert cases.data["vars"] == [Variable(f) for f in fs]
    assert cases.data["cases"] == [[0, 0, 0, 2], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]
    cons, sets, proofs = case_premises(s, cases)
    assert len(cons) == 5 and len(sets) == 4 and len(proofs) == 4
    for a, leaves, j in zip(cases.data["cases"], cases.data["discharges"], proofs, strict=True):
        names = ("f0", "f1", "f2", "f3")
        assert [s.log[k].fact for k in leaves] == [EqZero(minus(s, f, c)) for f, c in zip(names, a, strict=True)]
        assert s.log[j].fact == cases.fact and s.log.scope(j) == set(leaves)
        assert {s.log[k].rule for k in s.log.reach(j)} == {"Rewrite", "Assume", "Zero"}
    assert not s.log.scope(root) and not s.log.holes(root)


def test_cases_ranges_a8s_third_example():
    # A8: s in {0, 1, 2}, r in [0, 10] and u - r - s^2 = 0. Rule H, from the
    # rejected equation u = z: in the case s = c, Rewrite by s - c = 0 gives
    # r - u + c^2 = 0, and the open end (Match, Interval, Reduce, Rewrite)
    # u in [c^2, 10 + c^2]; Weaken widens each to [0, 14], the Cases
    # concludes it, and Narrow's Meet stores it.
    s = PolySolver(VarTable(), declared=["s", "r", "u", "z"])
    s.add_premise(mul3("s"), "set:s")
    s.add_range("r", 0, 10, "r")
    s.add_premise([["u", "-", "r"], "-", ["s", "*", "s"]], "u")
    s.propagate()
    s.add_solved_all([("u", "z", "hint")])
    d = s._domains[s.table.var("u")]
    assert (d.lo, d.hi) == (0, 14) and s.case_hulls == 1
    assert rules(s, d.range_entry) == ("Meet", ["FullRange", "Cases"])
    at, cases = cases_of(s, d.range_entry)
    assert cases.fact == Range(var(s, "u"), 0, 14) and cases.data["cases"] == [[0], [1], [2]]
    cons, sets, proofs = case_premises(s, cases)
    assert not cons and [s.log[j].fact for j in sets] == [InSet(var(s, "s"), frozenset({0, 1, 2}))]
    for c, j in zip((0, 1, 2), proofs, strict=True):
        assert rules(s, j) == ("Weaken", ["Rewrite"])
        moved = s.log[j].premises[0]
        assert s.log[moved].fact == Range(var(s, "u"), c * c, 10 + c * c)
        assert rules(s, moved) == ("Rewrite", ["Match", "Reduce"])
        assert rules(s, s.log[moved].premises[1]) == ("Reduce", ["Interval"])
        put = s.log[s.log[moved].premises[0]].premises[0]
        assert rules(s, put) == ("Rewrite", ["Assume", "Match"])
        assert s.log[s.log[put].premises[0]].fact == EqZero(minus(s, "s", c))
    assert not s.log.scope(d.range_entry) and not s.log.holes(d.range_entry)


def test_a_qc_case_proved_in_a_fork_is_adopted():
    # c in {0, 1}, c (1 - a) = 0 and a x = 0: the goal c x = 0 holds where
    # c = 0 (Zero, read back), and where c = 1 only in a fork, whose
    # propagation pins a = 1 and then x = 0. The fork's proof rests on its
    # own Assume leaf c - 1 = 0, through c's pin; the parent adopts it, and
    # the Cases discharges that leaf for the case c = 1.
    s = chain()
    v = s.implies(["c", "*", "x"])
    root = s.proof_of(v)
    at, cases = cases_of(s, root)
    assert cases.data["cases"] == [[0], [1]]
    _, _, (zero, one) = case_premises(s, cases)
    (mine,), (forks,) = cases.data["discharges"]
    assert s.log[mine].fact == EqZero(var(s, "c")) and s.log[forks].fact == EqZero(minus(s, "c", 1))
    assert s.log.scope(zero) == {mine} and s.log.scope(one) == {forks}
    assert s.log[forks].data["tag"] == "assume case c = 1"  # the fork's own leaf
    assert "Pin" in reached(s, one) and s.forks == 1
    assert not s.log.scope(root) and not s.log.holes(root)


def test_unit_cancel_reads_q_prime_by_cases():
    # In a fork with s != 0, f := x (y - z) / s and the goal f = 0: rule U
    # clears the inverse, and q' = x (y - z) holds by rule QC (x in {0, 1};
    # x = 1 leaves y - z, a premise). UnitCancel cites the Cases.
    t = PolySolver(VarTable(), declared=["s", "x", "y", "z"])
    t.add_premise(["x", "*", ["x", "-", 1]], "bool:x")
    t.add_premise(["y", "-", "z"], "yz")
    t.propagate()
    seeds = {t.table.var(n) for n in ("s", "x", "y", "z")}
    fork = t._assuming(P.var_poly(t.table.var("s")), seeds, "s != 0", nonzero=True)
    v = fork.implies("f", t.make_defs({"f": Quotient(["x", "*", ["y", "-", "z"]], "s")}))
    assert isinstance(v, Implied) and v.rule == "unit-cancel"
    root = fork.proof_of(v)
    (unit,) = entries(fork, root, "UnitCancel")
    assert "Cases" in reached(fork, unit) and not fork.log.holes(root)
    assert {fork.log[j].rule for j in fork.log.scope(root)} == {"Def", "Assume"}


def test_a_goal_about_x_and_y_rests_on_no_name():
    # A4's Define example: the caller's x + 2y in [0, 3] is named r, with
    # r - (x + 2y) = 0 and r in [0, 3], and IB narrows the bytes x and y to
    # [0, 3] and [0, 1] from r's range. The goal x + y in [0, 4] reads those
    # ranges, so its derivation reaches r's Name leaf; Define discharges it,
    # and the answer rests on the caller's facts alone.
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_range("x", 0, 255, "rx")
    s.add_range("y", 0, 255, "ry")
    name = s.add_range_of(["x", "+", [2, "*", "y"]], 0, 3, "chk")
    s.propagate()
    v = s.bounded(["x", "+", "y"], 4)
    root = s.proof_of(v)
    define = s.log[root]
    (leaf,) = define.data["discharges"]
    assert define.rule == "Define" and define.data["r"] == Variable(s.table.var(name))
    assert s.log[leaf].rule == "Name" and leaf in s.log.leaves(define.premises[0])
    assert define.fact == s.log[define.premises[0]].fact == Range(Written.of(["x", "+", "y"]), 0, 4)
    assert {s.log[j].rule for j in s.log.leaves(root)} == {"Input"}
    assert s.proof_of(v) == root  # made once


def test_names_are_defined_newest_first():
    # r1 names a + b (in [0, 255]); a = r1 - b is accepted, and RT moves a's
    # range [0, 10] onto the new name r2 of r1 - b: r2's definition mentions
    # r1. b's range, given then, narrows to [0, 255] by IB on r2's premise.
    # The goal b in [0, 255] rests on both Name leaves: Define discharges
    # r2's first (inner), when r1 is still in r1's leaf and r2's, then r1's.
    s = PolySolver(VarTable(), declared=["a", "b"])
    s.add_range("a", 0, 10, "ra")
    r1 = s.table.var(s.add_range_of(["a", "+", "b"], 0, 255, "lookup"))
    s.add_solved_all([("a", [s.table.name(r1), "-", "b"], "h:a")])
    s.add_range("b", 0, 300, "rb")
    s.propagate()
    (r2,) = set(s._name_premise) - {r1}
    root = s.proof_of(s.bounded("b", 255))
    outer = s.log[root]
    inner = s.log[outer.premises[0]]
    assert (outer.rule, inner.rule) == ("Define", "Define")
    assert (outer.data["r"].v, inner.data["r"].v) == (r1, r2)
    (newer,) = inner.data["discharges"]
    assert r1 in P.variables_of(dict(s.log[newer].fact.e))  # r2 - (r1 - b) = 0
    assert {s.log[j].rule for j in s.log.leaves(root)} == {"Input"}


def test_a_goal_never_mentions_an_internal_name():
    # Define could not discharge r from a goal, or from a definition, that
    # mentions it: implies, bounded, entails and make_defs refuse r.
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_range("x", 0, 255, "rx")
    s.add_range("y", 0, 255, "ry")
    r = s.add_range_of(["x", "+", "y"], 0, 3, "chk")
    s.propagate()
    with pytest.raises(UndefinedVariable, match="internal name"):
        s.implies([r, "-", "x"])
    with pytest.raises(UndefinedVariable, match="internal name"):
        s.bounded(r, 3)
    with pytest.raises(UndefinedVariable, match="internal name"):
        # Even where an option without r holds: the AnyOf fact would mention r.
        s.entails([AnyOf((("one", (Zero(["x", "-", "x"]),)), ("two", (Bounded(r, 3),))))])
    with pytest.raises(InvalidDefs, match="internal name"):
        s.make_defs({"f": [r, "+", 1]})
    assert isinstance(s.bounded(["x", "+", "y"], 6), Implied)  # the caller's own names are fine


def test_a_bounded_answer_is_interval_reduce_rewrites_and_weaken():
    # x in [0, 15], y := x + 1 accepted, f := y + x. The goal f - 1 in
    # [0, 40] expands to 2x: Interval 0 <= N(2x) <= 30, Reduce (j = 0) 2x in
    # [0, 30], then Rewrites by y's equation and f's definition back to
    # f - 1, and Weaken to [0, 40].
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_range("x", 0, 15, "rx")
    s.add_premise(["y", "-", ["x", "+", 1]], "c")
    s.add_solved_all([("y", ["x", "+", 1], "h:y")])
    defs = s.make_defs({"f": ["y", "+", "x"]})
    q = ["f", "-", 1]
    root = s.proof_of(s.bounded(q, 40, defs))
    assert rules(s, root) == ("Weaken", ["Rewrite"]) and s.log[root].fact == Range(Written.of(q), 0, 40)
    by_f = s.log[root].premises[0]
    assert s.log[by_f].fact == Range(Written.of(q), 0, 30) and rules(s, by_f) == ("Rewrite", ["Def", "Rewrite"])
    by_y = s.log[by_f].premises[1]
    assert s.log[by_y].data["x"] == Variable(s.table.var("y"))
    reduced = s.log[by_y].premises[1]
    assert rules(s, reduced) == ("Reduce", ["Interval"]) and s.log[reduced].data == {"j": 0}
    assert s.log[reduced].fact == Range(poly(s, {"x": 2}), 0, 30)
    assert {s.log[j].rule for j in s.log.leaves(root)} == {"Input", "Def"}
    # Nothing rewrote x: Weaken alone takes the reading to x as asked.
    root = s.proof_of(s.bounded("x", 15))
    assert rules(s, root) == ("Weaken", ["Reduce"]) and s.log[root].fact == Range(Written.of("x"), 0, 15)


def test_an_any_of_answer_is_any_of_from_the_option_that_held():
    # Option "one" (x - 3 = 0) is not implied; option "two" is: y in [0, 16]
    # and y = x + 1. AnyOf, with i = 1, reads the proofs of its two goals.
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_range("x", 0, 15, "rx")
    s.add_premise(["y", "-", ["x", "+", 1]], "c")
    s.add_solved_all([("y", ["x", "+", 1], "h:y")])
    two = (Bounded("y", 16), Zero(["y", "-", ["x", "+", 1]]))
    v = s.entails([AnyOf((("one", (Zero(["x", "-", 3]),)), ("two", two)))])
    assert v.chosen == ("two",)
    root = s.proof_of(v)
    facts = (Range(Written.of("y"), 0, 16), EqZero(Written.of(two[1].e)))
    assert s.log[root].fact == AnyOfFact(((EqZero(Written.of(["x", "-", 3])),), facts))
    assert rules(s, root) == ("AnyOf", ["Weaken", "Rewrite"]) and s.log[root].data == {"i": 1}
    assert tuple(s.log[j].fact for j in s.log[root].premises) == facts
    # Several goals: AnyOf with one option, the goals' facts.
    v = s.entails([Bounded("x", 15), two[1]])
    root = s.proof_of(v)
    assert s.log[root].fact == AnyOfFact(((Range(Written.of("x"), 0, 15), facts[1]),))
    assert s.log[root].rule == "AnyOf" and s.log[root].data == {"i": 0}


def test_a_bounded_goal_splits_on_a_guard():
    # m := (y = 0 ? 0 : 1) with y in [0, 1]: m + y in [0, 2] holds in both
    # forks (0 and 2), and Split over the two discharges their assumptions.
    s = PolySolver(VarTable(), declared=["y"])
    s.add_range("y", 0, 1, "ry")
    defs = s.make_defs({"m": Cond("y", 0, 1)})
    q = ["m", "+", "y"]
    root = s.proof_of(s.bounded(q, 2, defs))
    split = s.log[root]
    assert split.rule == "Split" and split.fact == Range(Written.of(q), 0, 2)
    assert [s.log[j].fact for j in split.premises] == [split.fact, split.fact]
    assert {s.log[j].rule for j in s.log.leaves(root)} == {"Input", "Def"}
