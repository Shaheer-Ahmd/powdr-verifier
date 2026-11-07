"""Explicit source tuple tables grant only their actual, active argument bounds."""

import pytest

from src.polysolver import Implied, VarTable
from src.redesign.adapter import reference_solver
from src.redesign.circuit import Circuit, load_step, load_substitutions
from src.redesign.interface import check_with_interface
from src.redesign.table_context import TupleTableContext


def source(args=("x", "y"), mult=1, sizes=(16, 32), errors=()):
    context = TupleTableContext({7: sizes} if sizes is not None else {}, errors)
    return Circuit.from_machine(
        "source",
        {
            "constraints": [],
            "bus_interactions": [{"id": 7, "mult": mult, "args": list(args)}],
        },
        context,
    )


def test_active_configured_tuple_gives_its_two_exact_bounds_and_dimensions():
    ref = source()
    solver = reference_solver(VarTable(), ref)
    assert solver.interval("x").hi == 15 and solver.interval("y").hi == 31
    assert any("tuple=16x32" in tag for tag in solver.interval("x").support)


@pytest.mark.parametrize(
    "sizes,errors",
    [
        (None, ()),
        ((3, 16), ()),
        ((256,), ()),
        ((True, 32), ()),
        ((16, 32), ("inconsistent reference tuple descriptor",)),
    ],
)
def test_absent_malformed_or_inconsistent_environment_never_grants_bounds(
    sizes, errors
):
    solver = reference_solver(VarTable(), source(sizes=sizes, errors=errors))
    assert not solver._domains and not solver._conditional_ranges


@pytest.mark.parametrize("gate", [0, "gate"])
def test_disabled_or_unproved_gate_has_no_unconditional_tuple_bound(gate):
    solver = reference_solver(VarTable(), source(mult=gate))
    assert not solver._domains
    assert all(record.gate == gate for record in solver._conditional_ranges)


def test_independently_checked_active_selector_enables_tuple_bounds():
    solver = reference_solver(VarTable(), source(mult="gate"), active_selector="gate")
    assert solver.interval("x").hi == 15
    assert any("active-selector" in tag for tag in solver.interval("x").support)


def test_nonlinear_argument_uses_a_fresh_ranged_reference_abbreviation():
    expression = ["x", "*", "y"]
    ref = source(args=(expression, "z"))
    solver = reference_solver(VarTable(), ref)
    proxies = [
        solver.table.name(v)
        for v in solver.declared
        if solver.table.name(v) not in ref.columns
        and v in solver._domains
        and solver._domains[v].hi == 15
    ]
    assert len(proxies) == 1
    assert isinstance(solver.implies_equal(expression, proxies[0]), Implied)
    assert solver.interval("z").hi == 31


def test_tuple_expression_range_proves_a_unique_integer_decomposition():
    expression = [[513, "-", "low"], "*", pow(256, -1, 2013265921)]
    solver = reference_solver(
        VarTable(), source(args=("low", expression), sizes=(256, 256))
    )
    assert isinstance(solver.implies_equal("low", 1), Implied)


def test_no_ranges_switch_suppresses_tuple_interpretation():
    solver = reference_solver(VarTable(), source(), use_ranges=False)
    assert not solver._domains and not solver._conditional_ranges


def test_actual_multiply_outputs_and_all_twelve_interface_fields_are_proved():
    (report,) = check_with_interface(
        load_step("keccak", "2104552", "013"),
        load_step("keccak", "2104552", "014"),
        load_substitutions("keccak", "2104552"),
        ["completeness"],
        rv32_zero_register=True,
    )
    assert report.verified
    assert len(report.obligations) == 474
