"""The store's writes and the log: what each record's entry is, while rules still leave Holes."""

from src.polysolver import PolySolver, VarTable
from src.polysolver import poly as P
from src.polysolver.proof import EqZero, InSet, NonZero, Range, Written
from tests.log_check import check_rewrite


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


def test_a_one_hot_select_pin_writes_the_set_0():
    # a, b, c in [0, 1] are ranges, and a + b + c - 1 = 0 makes them a group.
    # The selector b + 2c - 2 = 0 picks c, so a and b get the set {0}, not
    # the range [0, 0]: Filter by their ranges, then Hull. OneHotSelect does
    # not record itself yet, so the set it gives is a Hole; the pin reads
    # the set.
    s = PolySolver(VarTable(), declared=["a", "b", "c"], integer_bounds=False)
    for n in "abc":
        s.add_range(n, 0, 1, f"r_{n}")
    s.add_premise([[["a", "+", "b"], "+", "c"], "-", 1], "sum")
    s.add_premise([["b", "+", [2, "*", "c"]], "-", 2], "sel")
    s.propagate()
    a = s.table.var("a")
    d = s._domains[a]
    assert d.values == {0} and (d.lo, d.hi) == (0, 0)
    assert rules(s, d.set_entry) == ("Filter", ["Hole", "Meet"])
    hole = s.log[s.log[d.set_entry].premises[0]]
    assert hole.fact == InSet(((((a, 1),), 1),), frozenset({0})) and hole.data["site"] == "_rule_o_selector"
    assert rules(s, d.range_entry) == ("Hull", ["Filter"])
    assert rules(s, s._solved_entry[a]) == ("Pin", ["Filter"])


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
    s = PolySolver(VarTable(), declared=["a", "b"])
    name = s.add_range_of(["a", "+", "b"], 0, 255, "r")
    d = s._domains[s.table.var(name)]
    assert rules(s, d.range_entry) == ("Meet", ["FullRange", "Rewrite"])
    moved = s.log[d.range_entry].premises[1]
    assert rules(s, moved) == ("Rewrite", ["Name", "Input"])
    assert s.log[s._premises[-1].entry].rule == "Name"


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
