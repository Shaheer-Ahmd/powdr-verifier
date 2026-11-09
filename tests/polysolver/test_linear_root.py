"""linear_root proposes the value that zeroes an affine expression; extend_defs adds definitions."""
import pytest

from src.polysolver import BABYBEAR, InvalidDefs, PolySolver, VarTable
from src.polysolver import poly as P

PR = BABYBEAR


def test_root_of_the_inlined_timestamp_limb():
    # 15360 = -2^-17 in BabyBear, so 15360*x - 61440 is (4 - x)/2^17: zero at x = 4.
    s = PolySolver(VarTable(), declared=[])
    assert s.linear_root([[15360, "*", "x"], "-", 61440], "x") == 4


def test_root_after_definitions():
    # x - y with y := 7 is affine in x once y is read through its definition.
    s = PolySolver(VarTable(), declared=[])
    defs = s.make_defs({"y": 7})
    assert s.linear_root(["x", "-", "y"], "x", defs) == 7


@pytest.mark.parametrize(
    "e",
    [
        ["x", "*", "x"],  # not linear
        ["x", "+", "y"],  # another variable is left
        17,  # x does not occur
        [["x", "+", 1], "-", "x"],  # x cancels
    ],
)
def test_no_root(e):
    s = PolySolver(VarTable(), declared=["y"])
    assert s.linear_root(e, "x") is None


def test_split_linear():
    t = VarTable()
    x, y = t.var("x"), t.var("y")
    a = {((x, 1), (y, 1)): 2, ((x, 1),): 3, ((y, 1),): 5, (): 1}  # 2xy + 3x + 5y + 1
    assert P.split_linear(a, x) == ({((y, 1),): 2, (): 3}, {((y, 1),): 5, (): 1})
    assert P.split_linear({((x, 2),): 1}, x) is None


def test_extend_defs_adds_and_checks():
    s = PolySolver(VarTable(), declared=["y"])
    base = s.make_defs({"a": ["y", "+", 1]})
    more = s.extend_defs(base, {"b": 0})
    assert more.defines(s.table.var("a")) and more.defines(s.table.var("b"))
    assert not base.defines(s.table.var("b"))  # the original is unchanged
    with pytest.raises(InvalidDefs):
        s.extend_defs(base, {"y": 0})  # D1: y is declared
