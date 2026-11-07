"""Checked source factor aliases propagate bounded carry equalities."""

from itertools import product

from src.polysolver import Implied, PolySolver, Unknown, VarTable
from src.redesign.affine import close_factor_equalities


def fixture(p=101, radix=4, width=None):
    names = ["a0", "b0", "a1", "b1"]
    solver = PolySolver(VarTable(), names, p=p, max_terms=p - 1)
    difference = lambda i: [f"a{i}", "-", f"b{i}"]
    low = [pow(radix, -1, p), "*", difference(0)]
    high = [
        [pow(radix * radix, -1, p), "*", difference(0)],
        "+",
        [pow(radix, -1, p), "*", difference(1)],
    ]
    for i, factor in enumerate((low, high)):
        solver.add_premise([factor, "*", [factor, "-", 1]], f"source-carry-{i}")
    for name in names:
        solver.add_range(
            name, 0, radix - 1 if width is None else width, name + "-range"
        )
    return solver


def test_source_factor_aliases_close_successive_carries_without_hint_counter_changes():
    solver = fixture()
    counters = solver.solved_accepted, solver.solved_rejected
    assert close_factor_equalities(solver) == 2
    assert (
        solver.solved_accepted == counters[0] and solver.solved_rejected == counters[1]
    )
    for i in (0, 1):
        assert isinstance(solver.implies_equal(f"a{i}", f"b{i}"), Implied)
    assert close_factor_equalities(solver) == 0


def test_wide_source_ranges_admit_distinct_carry_roots():
    solver = fixture(width=4)
    assert close_factor_equalities(solver) == 0
    assert isinstance(solver.implies_equal("a0", "b0"), Unknown)
    # a0=4,b0=0,a1=3,b1=0 makes both source Boolean carries 1.
    assert 4 * pow(4, -1, 101) % 101 == 1
    assert (4 * pow(16, -1, 101) + 3 * pow(4, -1, 101)) % 101 == 1


def test_zero_budgets_leave_the_source_store_unchanged():
    for cap in ("max_equations", "max_rounds"):
        solver = fixture()
        before = dict(solver._solved)
        assert close_factor_equalities(solver, **{cap: 0}) == 0
        assert solver._solved == before


def test_all_small_prime_reference_models_satisfy_accepted_aliases():
    for p, radix in ((5, 2), (7, 2), (11, 3)):
        solver = fixture(p, radix)
        assert close_factor_equalities(solver) == 2
        models = 0
        for a0, b0, a1, b1 in product(range(radix), repeat=4):
            low = (a0 - b0) * pow(radix, -1, p) % p
            high = (
                (a0 - b0) * pow(radix * radix, -1, p) + (a1 - b1) * pow(radix, -1, p)
            ) % p
            if low * (low - 1) % p or high * (high - 1) % p:
                continue
            models += 1
            assert a0 == b0 and a1 == b1
        assert models
