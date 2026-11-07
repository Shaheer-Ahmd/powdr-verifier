"""Computed-output aliases are checked proposals, not extra facts."""

import pytest

from src.polysolver import Implied, PolySolver, VarTable
from src.redesign.source_definitions import check_source_definitions


def test_explicit_output_exposes_finite_parameters_to_existing_query_rule():
    solver = PolySolver(VarTable(), ["output", "flag", "other", "data"])
    source = ["output", "-", [["flag", "*", "other"], "*", "data"]]
    solver.add_premise(source, "actual-source")
    for name in ("flag", "other"):
        solver.add_premise([name, "*", [name, "-", 1]], name + "-boolean")
    solver.add_premise([["flag", "+", "other"], "-", 1], "one-hot")
    solver.propagate()
    before = solver.implies("output")
    assert not isinstance(before, Implied)
    assert check_source_definitions(solver, [(source, "actual-source")]) == 1
    verdict = solver.implies("output")
    assert isinstance(verdict, Implied) and verdict.rule == "finite-identity"
    assert solver.solved_accepted == 0
    assert any(tag.startswith("source-definition:") for tag, _, _ in solver.solved_log)


def test_unknown_candidate_equation_cannot_become_a_source_definition():
    solver = PolySolver(VarTable(), ["output", "a", "b"])
    proposed = ["output", "-", ["a", "*", "b"]]
    assert check_source_definitions(solver, [(proposed, "untrusted-proposal")]) == 0
    assert not solver._solved
    assert not isinstance(solver.implies(proposed), Implied)


def test_small_finite_parameters_and_ambiguous_outputs_are_preserved():
    solver = PolySolver(VarTable(), ["flag", "a", "b", "output"])
    definition = ["flag", "-", ["a", "*", "b"]]
    solver.add_premise(definition, "actual-source")
    solver.add_range("flag", 0, 1, "boolean-parameter")
    assert check_source_definitions(solver, [(definition, "actual-source")]) == 0
    ambiguous = [["flag", "+", "output"], "-", ["a", "*", "b"]]
    # Two unrestricted possible outputs are not an orientation hint.
    solver = PolySolver(VarTable(), ["flag", "a", "b", "output"])
    solver.add_premise(ambiguous, "ambiguous")
    assert check_source_definitions(solver, [(ambiguous, "ambiguous")]) == 0


def test_definition_cycles_and_caps_never_install_unchecked_aliases():
    solver = PolySolver(VarTable(), ["x", "y", "z"])
    sources = [
        (["x", "-", ["y", "*", "z"]], "x-source"),
        (["y", "-", ["x", "*", "z"]], "y-source"),
    ]
    for expression, tag in sources:
        solver.add_premise(expression, tag)
    assert check_source_definitions(solver, sources, max_proposals=0) == 0
    assert check_source_definitions(solver, sources) == 1
    assert not isinstance(solver.implies("y"), Implied)
    solver = PolySolver(VarTable(), ["out", "a", "b", "c"])
    large = [
        "out",
        "-",
        [[["a", "*", "b"], "+", ["a", "*", "c"]], "+", ["b", "*", "c"]],
    ]
    solver.add_premise(large, "large-source")
    assert (
        check_source_definitions(solver, [(large, "large-source")], max_rhs_terms=2)
        == 0
    )


@pytest.mark.parametrize(
    "block,instance",
    [
        ("2099680", 0),
        ("2103324", 11),
        ("2103472", 0),
        ("2103472", 1),
        ("2103880", 0),
        ("2103948", 1),
        ("2103948", 4),
        ("2103992", 2),
    ],
)
def test_real_computed_high_bytes_close_with_existing_finite_identity_rule(
    block, instance
):
    from src.redesign.circuit import load_step
    from src.redesign.interface import _reference

    before = load_step("keccak", block, "002")
    solver = _reference(
        VarTable(), before, True, (), True, True, True, rv32_zero_register=True
    ).solver
    check_source_definitions(
        solver, [(e, f"{before.label}:c{i}") for i, e in enumerate(before.constraints)]
    )
    mult = next(
        name for name in before.columns if name.startswith(f"needs_write_{instance}@")
    )
    for limb in (1, 2, 3):
        name = next(
            name
            for name in before.columns
            if name.startswith(f"write_data__{limb}_{instance}@")
        )
        assert isinstance(solver.implies([mult, "*", name]), Implied)
