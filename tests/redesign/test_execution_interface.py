"""The ordered trace model is explicit and cannot manufacture role proofs."""

from src.polysolver import Implied, PolySolver, Unknown, VarTable
from src.redesign.circuit import Circuit
from src.redesign.execution_interface import (
    checked_execution_aliases,
    compile_execution_context,
)


def row(mult, pc, ts):
    return {"id": 0, "mult": mult, "args": [pc, ts]}


def circuit(rows, constraints=()):
    return Circuit.from_machine(
        "test", {"constraints": list(constraints), "bus_interactions": rows}
    )


def solver(c):
    s = PolySolver(VarTable(), c.columns)
    for i, q in enumerate(c.constraints):
        s.add_premise(q, f"c{i}")
    s.propagate()
    return s


def chain():
    return circuit(
        [
            row(-1, 1, "t0"),
            row(1, 2, ["t0", "+", 3]),
            row(-1, 2, "t1"),
            row(1, 3, ["t1", "+", 3]),
        ]
    )


def add_context(s, context):
    for expression, tag in context.equations:
        s.add_premise(expression, tag)
    s.propagate()


def test_contract_is_explicit_and_compiler_does_not_mutate_store():
    c = chain()
    s = solver(c)
    goal = ["t1", "-", ["t0", "+", 3]]
    assert isinstance(s.implies(goal), Unknown)
    absent = compile_execution_context(s, c)
    assert not absent.supported and not absent.equations
    context = compile_execution_context(s, c, ordered_trace=True)
    assert context.supported and len(context.equations) == 3
    assert all("CONTRACT:EXEC_ORDERED:" in tag for _, tag in context.equations)
    assert isinstance(s.implies(goal), Unknown)
    add_context(s, context)
    assert isinstance(s.implies(goal), Implied)
    assert isinstance(s.implies(["t1", "-", ["t0", "+", 4]]), Unknown)


def test_checked_aliases_normalize_without_counting_as_powdr_hints():
    c = chain()
    s = solver(c)
    add_context(s, compile_execution_context(s, c, ordered_trace=True))
    aliases = checked_execution_aliases(s, c)
    assert len(aliases) == 1 and isinstance(aliases[0].verdict, Implied)
    assert s.normal_form("t1") == s.normal_form(["t0", "+", 3])
    assert s.solved_accepted == s.solved_rejected == 0
    assert s.solved_log and all(
        not tag.startswith("hint:") for tag, _, _ in s.solved_log
    )
    assert any("CONTRACT:EXEC_ORDERED:" in p for p in aliases[0].verdict.premises)


def test_aliases_without_contract_are_rejected_without_assumption_leakage():
    c = chain()
    s = solver(c)
    aliases = checked_execution_aliases(s, c)
    assert aliases and all(isinstance(a.verdict, Unknown) for a in aliases)
    assert s.normal_form("t1") != s.normal_form(["t0", "+", 3])


def test_unknown_or_wrong_roles_do_not_become_contract_premises():
    for rows in (
        [row(-1, 1, "t0"), row(-1, 2, "t1")],
        [row("g", 1, "t0"), row(["-", "g"], 2, "t1")],
    ):
        c = circuit(rows)
        context = compile_execution_context(solver(c), c, ordered_trace=True)
        assert not context.supported and not context.equations


def test_inactive_and_symbolic_boolean_gates_are_supported_and_fields_gated():
    for gate, constraints in [(0, []), ("g", [["g", "*", ["g", "-", 1]]])]:
        c = circuit(
            [
                row(["-", gate], 1, "t0"),
                row(gate, 2, ["t0", "+", 3]),
                row(["-", gate], 2, "t1"),
                row(gate, 8, ["t1", "+", 3]),
            ],
            constraints,
        )
        s = solver(c)
        context = compile_execution_context(s, c, ordered_trace=True)
        assert context.supported
        add_context(s, context)
        assert isinstance(s.implies([gate, "*", ["t1", "-", ["t0", "+", 3]]]), Implied)
        # An inactive row's arbitrary payload must never become an unconditional equality.
        assert isinstance(s.implies(["t1", "-", ["t0", "+", 3]]), Unknown)


def test_conflicting_active_links_and_partial_accesses_are_rejected():
    for c in (
        circuit([row(-1, 1, 5)]),
        circuit([row(-1, 1, 5), row(1, 2, 8), row(-1, 3, 9), row(1, 4, 12)]),
        circuit([{"id": 0, "mult": -1, "args": [1]}, row(1, 2, 8)]),
        circuit([row(-1, 1, 5), row(1, 2, 8), row(0, 2, 8), row(0, 3, 11)]),
    ):
        context = compile_execution_context(solver(c), c, ordered_trace=True)
        assert not context.supported and not context.equations


def test_empty_and_single_access_need_no_interior_contract():
    for c in (circuit([]), circuit([row(-1, 1, "t"), row(1, 2, ["t", "+", 1])])):
        context = compile_execution_context(solver(c), c)
        assert context.supported and not context.equations
