"""Rule H (case hull): a rejected equation's variable with no range gets the hull of the
ranges that premises give it in every case of a finite-set group."""

from src.polysolver import Implied, PolySolver, Unknown, VarTable

from .test_spec import add, mul, sub


def one_hot(*extra, **kw):
    """f, g, h in {0, 1} with exactly one 1; r in [0, 16383] and y = 4 r - f g.

    Reading f g over the box [0, 1]^2 gives y in [-1, 65532], which crosses 0;
    in every case f g = 0, so y is in [0, 65532]."""
    s = PolySolver(VarTable(), declared=["f", "g", "h", "r", "y", *extra], **kw)
    for x in ("f", "g", "h"):
        s.add_premise(mul(x, sub(x, 1)), f"bool:{x}")
    s.add_premise(sub(add("f", "g", "h"), 1), "one-hot")
    s.add_range("r", 0, 16383, "r")
    s.add_premise(sub(sub(mul(4, "r"), "y"), mul("f", "g")), "y")
    s.propagate()
    return s


def test_a_rejected_equation_ranges_its_variable():
    s = one_hot("z")
    assert s.interval("y") is None
    (v,) = s.add_solved_all([("y", "z", "hint")])
    assert isinstance(v, Unknown)  # z is still free
    assert s.interval("y")[:2] == (0, 65532)
    assert (s.case_hulls, s.case_hull_tries) == (1, 1)
    tags = s._domains[s._var("y")].tags
    assert {"y", "one-hot", "r"} <= set(tags)


def test_the_hull_covers_cases_that_differ():
    """f, g in {0, 1, 2} with f + g = 2: f g is 0, 1, 0, so y = 4 r + f g is in
    [0, 65532], [1, 65533], [0, 65532]: the hull is [0, 65533]."""
    s = PolySolver(VarTable(), declared=["f", "g", "r", "y", "z"])
    for x in ("f", "g"):
        s.add_premise(mul(mul(x, sub(x, 1)), sub(x, 2)), f"set:{x}")
    s.add_premise(sub(add("f", "g"), 2), "sum")
    s.add_range("r", 0, 16383, "r")
    s.add_premise(add(sub(mul(4, "r"), "y"), mul("f", "g")), "y")
    s.propagate()
    s.add_solved_all([("y", "z", "hint")])
    assert s.interval("y")[:2] == (0, 65533)


def test_a_case_without_a_range_gives_nothing():
    """f y - r = 0: with f = 0 no premise mentions y, so that case gives no range."""
    s = PolySolver(VarTable(), declared=["f", "r", "y", "z"])
    s.add_premise(mul("f", sub("f", 1)), "bool:f")
    s.add_range("r", 0, 255, "r")
    s.add_premise(sub(mul("f", "y"), "r"), "fy")
    s.propagate()
    s.add_solved_all([("y", "z", "hint")])
    assert s.interval("y") is None and s.case_hulls == 0


def test_switched_off():
    s = one_hot("z", case_hull=False)
    s.add_solved_all([("y", "z", "hint")])
    assert s.interval("y") is None and s.case_hull_tries == 0


def test_the_ranges_let_a_merge_be_accepted():
    """Two pointers, each base or base - 65536 (a carry), each 4 r + f g for its
    own r, with one-hot flags. Without ranges z = y is open: one could be base
    and the other base - 65536. H ranges both at the rejection, so the carry
    factor is nonzero (rule NZ), y = base is proposed and accepted, and so is
    the merge."""
    s = one_hot("b", "r2", "z")
    s.add_range("b", 0, 255, "b")
    s.add_range("r2", 0, 16383, "r2")
    s.add_premise(sub(sub(mul(4, "r2"), "z"), mul("f", "g")), "z")
    for x in ("y", "z"):
        s.add_premise(mul(sub(x, "b"), add(sub(x, "b"), 65536)), f"carry:{x}")
    s.propagate()
    (v,) = s.add_solved_all([("z", "y", "merge")])
    assert isinstance(v, Implied)
    assert s.case_hulls == 2


def test_without_h_the_merge_is_rejected():
    s = one_hot("b", "r2", "z", case_hull=False)
    s.add_range("b", 0, 255, "b")
    s.add_range("r2", 0, 16383, "r2")
    s.add_premise(sub(sub(mul(4, "r2"), "z"), mul("f", "g")), "z")
    for x in ("y", "z"):
        s.add_premise(mul(sub(x, "b"), add(sub(x, "b"), 65536)), f"carry:{x}")
    s.propagate()
    (v,) = s.add_solved_all([("z", "y", "merge")])
    assert isinstance(v, Unknown)
