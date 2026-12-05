"""The store's writes and the log: what each record's entry is, while rules still leave Holes."""

from src.polysolver import Implied, PolySolver, VarTable
from src.polysolver import poly as P
from src.polysolver.proof import EqZero, InSet, IntRange, NonZero, Polynomial, Range, Written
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
