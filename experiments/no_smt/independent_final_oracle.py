"""Independent finite-model checks for final algebraic proof extensions.

Run from the experimental checkout:
    python experiments/no_smt/independent_final_oracle.py --output reports/independent-final-oracle.json
    python -S experiments/no_smt/independent_final_oracle.py --stdlib-only

The finite oracle evaluates written source polynomials in every allowed
small-field assignment. It does not reuse the production root enumerator
to decide which assignments are reference models.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import random
import sys
from functools import reduce
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from experiments.no_smt.benchmark import NoSMT

SEED = 1931702


def stdlib_check():
    from src.polysolver import Implied, PolySolver, VarTable
    from src.polysolver.root_cases import bounded_root_cases  # noqa: F401
    from src.redesign.affine import close_factor_equalities
    from src.redesign.source_definitions import check_source_definitions  # noqa: F401

    solver = PolySolver(VarTable(), ["x", "y"], p=101, max_terms=100)
    solver.add_range("x", 0, 3, "x-range")
    solver.add_range("y", 0, 3, "y-range")
    factor = [pow(4, -1, 101), "*", ["x", "-", "y"]]
    solver.add_premise([factor, "*", [factor, "-", 1]], "carry")
    assert close_factor_equalities(solver) == 1
    assert isinstance(solver.implies_equal("x", "y"), Implied)


def finite_oracles():
    from src.polysolver import PolySolver, VarTable, poly
    from src.polysolver.root_cases import bounded_root_cases
    from src.redesign.source_definitions import check_source_definitions

    rng = random.Random(SEED)
    checked = proved = assignments = 0
    for trial in range(240):
        p = 17
        solver = PolySolver(
            VarTable(),
            ["x", "b", "c"],
            p=p,
            max_terms=16,
            constants=False,
            one_hot=False,
            case_split=False,
            linear_combinations=False,
        )
        for name in ("b", "c"):
            solver.add_premise([name, "*", [name, "-", 1]], name + "-bool")
            # The exact finite domain is part of the reference fragment.
            # Its independent oracle below also restricts both parameters
            # to {0,1}, without calling the production fit enumerator.
            solver._narrow_domain(
                solver.table.var(name), 0, 1, [name + "-bool"], frozenset({0, 1})
            )
        coupled = trial % 3 == 0
        if coupled:
            solver.add_premise([["b", "+", "c"], "-", 1], "one-hot")
        lo = rng.randrange(4)
        hi = rng.randrange(max(lo + 1, 5), 17)
        solver.add_range("x", lo, hi, "x-range")
        factors = []
        root = rng.randrange(lo, hi + 1)
        for _ in range(rng.choice((2, 3))):
            coefficient = [
                rng.randrange(-2, 3),
                "+",
                [
                    [rng.randrange(-2, 3), "*", "b"],
                    "+",
                    [rng.randrange(-2, 3), "*", "c"],
                ],
            ]
            if trial % 2 == 0:
                factor = [coefficient, "*", ["x", "-", root]]
            else:
                factor = [
                    [coefficient, "*", "x"],
                    "+",
                    [
                        rng.randrange(-3, 4),
                        "+",
                        [
                            [rng.randrange(-2, 3), "*", "b"],
                            "+",
                            [rng.randrange(-2, 3), "*", "c"],
                        ],
                    ],
                ]
            factors.append(factor)
        source = factors[0]
        for factor in factors[1:]:
            source = [source, "*", factor]
        solver.add_premise(source, "source")

        def evaluate(expression, environment, p=p):
            return poly.expand(
                expression, lambda n: poly.const(environment[n], p), p, 4096
            ).get((), 0)

        models = []
        for x, b, c in itertools.product(range(lo, hi + 1), (0, 1), (0, 1)):
            environment = {"x": x, "b": b, "c": c}
            assignments += 1
            if coupled and b + c != 1:
                continue
            if evaluate(source, environment) == 0:
                models.append(environment)
        queries = [["x", "-", target] for target in {root, rng.randrange(p)}]
        queries.append(
            [
                "x",
                "-",
                [[rng.randrange(3), "*", "b"], "+", [rng.randrange(3), "*", "c"]],
            ]
        )
        for query in queries:
            proof = bounded_root_cases(solver, solver.normal_form(query))
            checked += 1
            if proof:
                proved += 1
                assert models and all(evaluate(query, env) == 0 for env in models), (
                    trial,
                    query,
                    models,
                )

    alias_models = 0
    for _ in range(20):
        p = 7
        solver = PolySolver(
            VarTable(),
            ["o", "a", "b", "c"],
            p=p,
            max_terms=6,
            constants=False,
            one_hot=False,
            case_split=False,
        )
        rhs = [
            [[rng.randrange(1, 7), "*", "a"], "*", "b"],
            "+",
            [[rng.randrange(1, 7), "*", "c"], "*", "c"],
        ]
        source = ["o", "-", rhs]
        solver.add_premise(source, "source")
        assert check_source_definitions(solver, [(source, "source")]) == 1
        normal_form = solver.normal_form("o")
        for a, b, c in itertools.product(range(p), repeat=3):
            environment = {"a": a, "b": b, "c": c}
            expected = poly.expand(
                rhs,
                lambda name, env=environment, prime=p: poly.const(env[name], prime),
                p,
                64,
            ).get((), 0)
            actual = (
                sum(
                    coefficient
                    * reduce(
                        lambda value, pair: (
                            value
                            * pow(environment[solver.table.name(pair[0])], pair[1], p)
                            % p
                        ),
                        monomial,
                        1,
                    )
                    for monomial, coefficient in normal_form
                )
                % p
            )
            assert actual == expected
            alias_models += 1
    assert proved > 0
    return {
        "seed": SEED,
        "root_families": 240,
        "root_queries": checked,
        "root_certificates": proved,
        "root_assignments": assignments,
        "alias_families": 20,
        "alias_models": alias_models,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--stdlib-only", action="store_true")
    args = parser.parse_args()
    with NoSMT() as guard:
        stdlib_check()
        result = {"stdlib_check": True}
        if not args.stdlib_only:
            result.update(finite_oracles())
        result["forbidden_attempts"] = guard.blocked
        result["source_sha256"] = {
            str(path): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in map(
                Path,
                (
                    "src/polysolver/root_cases.py",
                    "src/redesign/source_definitions.py",
                    "src/redesign/affine.py",
                    "src/polysolver/nonzero_factor.py",
                ),
            )
        }
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
