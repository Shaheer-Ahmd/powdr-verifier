"""The store's writes and the log: what each record's entry is, while rules still leave Holes."""

from src.polysolver import PolySolver, VarTable
from src.polysolver.proof import EqZero, InDomain, NonZero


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
    d = s._domains[s.table.var("x")]
    assert rules(s, d.entry) == ("Input", []) and s.log[d.entry].fact == InDomain(
        ((((s.table.var("x"), 1),), 1),), 0, 255
    )


def test_a_narrowed_domain_meets_the_old_one():
    s = PolySolver(VarTable(), declared=["x"])
    s.add_range("x", 0, 255, "a")
    s.add_range("x", 3, 300, "b")
    d = s._domains[s.table.var("x")]
    assert (d.lo, d.hi) == (3, 255)
    assert rules(s, d.entry) == ("Meet", ["Input", "Input"])
    s.add_range("x", 0, 1000, "c")  # changes nothing: no entry for it
    assert s._domains[s.table.var("x")].entry == d.entry


def test_pin_then_back_substitution():
    # y := x + 1 is accepted (a Hole until Accept records its proof); x - 5 = 0
    # gives x's domain {5} (Roots: a Hole), Pin gives x = 5, and y's value 6
    # is Rewrite of y's equation by x's.
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_premise([["y", "-", "x"], "-", 1], "A")
    s.add_solved_all([("y", ["x", "+", 1], "h:y")])
    s.add_premise(["x", "-", 5], "B")
    x, y = s.table.var("x"), s.table.var("y")
    assert rules(s, s._solved_entry[x]) == ("Pin", ["Hole"])
    assert rules(s, s._solved_entry[y]) == ("Rewrite", ["Hole", "Pin"])
    assert s.log[s._solved_entry[y]].fact == EqZero(((((y, 1),), 1), ((), s.p - 6)))
    (hole,) = s.log.holes(s._solved_entry[x])
    assert s.log[hole].data == {"site": "_rule_d", "tags": ("B",)}


def test_a_named_range_is_rewritten_from_the_callers():
    s = PolySolver(VarTable(), declared=["a", "b"])
    name = s.add_range_of(["a", "+", "b"], 0, 255, "r")
    d = s._domains[s.table.var(name)]
    assert rules(s, d.entry) == ("Rewrite", ["Input", "Name"])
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
