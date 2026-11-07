"""Affine root proposals use polynomial expansion, never interpolation."""

from src.polysolver import BABYBEAR, Opaque, PolySolver, VarTable
from src.polysolver.witness import linear_root


def test_affine_root_is_modular():
    solver = PolySolver(VarTable(), declared=())
    root = linear_root(solver, [[3, "*", "missing"], "+", 4], "missing")
    assert root == -4 * pow(3, -1, BABYBEAR) % BABYBEAR


def test_affine_root_uses_defs_and_solved_equations():
    solver = PolySolver(VarTable(), declared=("y",))
    solver.add_premise(["y", "-", 7], tag="y7")
    solver.propagate()
    defs = solver.make_defs({"z": ["y", "+", 2]})
    assert linear_root(solver, ["x", "-", "z"], "x", defs) == 9


def test_non_affine_polynomial_that_fools_three_samples_is_rejected():
    solver = PolySolver(VarTable(), declared=())
    cubic = [[["x", "*", ["x", "-", 1]], "*", ["x", "-", 2]], "+", "x"]
    assert linear_root(solver, cubic, "x") is None


def test_no_root_for_constant_zero_coefficient_or_opaque():
    solver = PolySolver(VarTable(), declared=("y",))
    assert linear_root(solver, ["x", "-", "x"], "x") is None
    assert linear_root(solver, ["x", "*", "y"], "x") is None
    assert (
        linear_root(solver, ["x", "+", "u"], "x", solver.make_defs({"u": Opaque({})}))
        is None
    )
