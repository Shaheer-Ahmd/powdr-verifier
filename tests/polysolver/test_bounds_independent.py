"""Independent model oracle for overlapping groups and private lookup proxies."""

from itertools import product
import random

from src.polysolver import Implied, VarTable
from src.polysolver.bounds import linear_bounds
from src.redesign.adapter import reference_solver
from src.redesign.circuit import Circuit


def test_overlapping_groups_and_signed_bounds_preserve_all_small_field_models():
    rng = random.Random(8875112)
    models, changed = 0, 0
    for p in (5, 7, 11, 17):
        for trial in range(2500):
            groups = []
            if trial % 3:
                groups = [
                    frozenset(rng.sample(range(4), rng.randrange(2, 5)))
                    for _ in range(rng.randrange(1, 4))
                ]
            booleans = set().union(*groups) if groups else set()
            ranges = {
                v: tuple(sorted(rng.sample(range(2 if v in booleans else p), 2)))
                for v in range(4)
            }
            for v in booleans:
                if rng.randrange(4) == 0:
                    value = rng.randrange(2)
                    ranges[v] = value, value
            coefficients = {
                v: rng.randrange(1, p) for v in range(4) if rng.randrange(5)
            }
            constant = rng.randrange(p)
            changes = linear_bounds(coefficients, constant, ranges, p, groups)
            changed += bool(changes)
            for assignment in product(
                *(range(lo, hi + 1) for lo, hi in ranges.values())
            ):
                if any(sum(assignment[v] for v in g) != 1 for g in groups):
                    continue
                if (
                    constant + sum(c * assignment[v] for v, c in coefficients.items())
                ) % p:
                    continue
                models += 1
                for v, (lo, hi) in changes.items():
                    assert lo <= assignment[v] <= hi, (
                        p,
                        coefficients,
                        constant,
                        ranges,
                        groups,
                        changes,
                        assignment,
                    )
    assert models > 200_000 and changed > 3000


def test_private_proxy_cannot_alias_a_reference_column_with_the_same_spelling():
    ref = Circuit.from_machine(
        "freshness",
        {
            "constraints": [["__lookup_range_0_0", "-", 99]],
            "bus_interactions": [
                {
                    "id": 3,
                    "mult": 1,
                    "args": [[[513, "-", "x"], "*", pow(256, -1, 2013265921)], 8],
                },
                {"id": 3, "mult": 1, "args": ["x", 8]},
                {"id": 3, "mult": 1, "args": [["y", "+", 1], 8]},
                {"id": 3, "mult": 1, "args": [["y", "+", 1], 2]},
            ],
        },
    )
    solver = reference_solver(VarTable(), ref, constants=True)
    assert isinstance(solver.implies(["__lookup_range_0_0", "-", 99]), Implied)
    assert isinstance(solver.implies(["x", "-", 1]), Implied)
    proxy_equations = [p for p in solver._premises if "lookup-range:b0:a0" in p.tag]
    assert proxy_equations and "__lookup_range_0_0_" in repr(proxy_equations[0].expr)
    # Identical expressions may share a proxy; both checks still restrict it.
    y_proxy = next(
        solver.table.var(p.expr[2])
        for p in solver._premises
        if "lookup-range:b2:a0" in p.tag
    )
    assert solver._domains[y_proxy].hi == 3
