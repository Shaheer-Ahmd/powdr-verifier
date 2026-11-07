"""The execution bridge's ordered local-trace contract, at the circuit layer.

The legacy verifier's ``ordered_permutation_check`` equates every odd-indexed
send with the following receive. Those equalities are an input model of a
consecutive APC window, not polynomial consequences of the unoptimized AIR.
Compiling that same named contract here is the redesign counterpart of the old
encoder. The polynomial solver remains unaware of buses or instruction order.

Only a checked alternating receive/send layout is accepted. Tuple equalities
are gated by the send multiplicity, so inactive rows do not acquire arbitrary
payload constraints. On active rows this is exactly the legacy contract.
No ordering, matching, or instruction facts are inferred from column names.
"""

from __future__ import annotations

from dataclasses import dataclass

from src.polysolver import Expr, Implied, PolySolver, Unknown, Verdict, variables

from .circuit import Circuit

EXECUTION_BRIDGE = 0
ORDERED_MODEL = "legacy-ordered-execution-v1"


@dataclass(frozen=True)
class ExecutionCheck:
    name: str
    expression: Expr | None
    verdict: Verdict
    detail: str

    @property
    def satisfied(self) -> bool:
        return isinstance(self.verdict, Implied)


@dataclass(frozen=True)
class ExecutionContext:
    model: str | None
    ordinals: tuple[int, ...]
    equations: tuple[tuple[Expr, str], ...]
    checks: tuple[ExecutionCheck, ...]

    @property
    def supported(self) -> bool:
        return all(check.satisfied for check in self.checks)


@dataclass(frozen=True)
class ExecutionAlias:
    column: str
    value: Expr
    tag: str
    verdict: Verdict


def _value(solver: PolySolver, expression: Expr) -> int | None:
    nf = solver.normal_form(expression)
    if nf == ():
        return 0
    if nf is not None and len(nf) == 1 and nf[0][0] == ():
        return nf[0][1]
    return None


def compile_execution_context(
    solver: PolySolver, reference: Circuit, *, ordered_trace: bool = False
) -> ExecutionContext:
    """Compile checked reference link premises, without adding any to solver.

    The caller explicitly selects the intended ordered-trace model. Role
    proofs use only the original reference store; an unknown role never
    becomes true merely because of the new contract equations. Obvious
    conflicting active links are rejected rather than exploiting a constant
    contradiction. An empty execution bus needs no contract.
    """
    rows = [
        (i, bi)
        for i, bi in enumerate(reference.bus_interactions)
        if bi["id"] == EXECUTION_BRIDGE
    ]
    ordinals = tuple(i for i, _ in rows)
    if not rows:
        return ExecutionContext(None, (), (), ())
    checks = []

    def structural(name, ok, detail):
        checks.append(
            ExecutionCheck(
                name,
                None,
                Implied("execution-layout")
                if ok
                else Unknown(detail, "execution-layout"),
                detail,
            )
        )

    structural(
        "execution:arity",
        all(len(bi.get("args", [])) == 2 for _, bi in rows),
        "every execution bridge row has [pc, timestamp]",
    )
    structural(
        "execution:alternating-count",
        len(rows) >= 2 and len(rows) % 2 == 0,
        "the list contains complete receive/send access pairs",
    )
    if not all(c.satisfied for c in checks):
        return ExecutionContext(
            ORDERED_MODEL if ordered_trace else None, ordinals, (), tuple(checks)
        )
    for access in range(len(rows) // 2):
        recv_i, recv = rows[2 * access]
        send_i, send = rows[2 * access + 1]
        expressions = (
            ("receive-role", [recv["mult"], "*", [recv["mult"], "+", 1]]),
            ("send-role", [send["mult"], "*", [send["mult"], "-", 1]]),
            ("access-activity", [recv["mult"], "+", send["mult"]]),
        )
        for kind, expression in expressions:
            verdict = solver.implies(expression)
            checks.append(
                ExecutionCheck(
                    f"execution:{kind}:{access}",
                    expression,
                    verdict,
                    f"reference bus rows {recv_i},{send_i}; checked before contract premises",
                )
            )
    if not all(c.satisfied for c in checks):
        return ExecutionContext(
            ORDERED_MODEL if ordered_trace else None, ordinals, (), tuple(checks)
        )
    if len(rows) > 2 and not ordered_trace:
        structural(
            "execution:ordered-contract",
            False,
            "interior bridge links require the named ordered local-trace contract",
        )
        return ExecutionContext(None, ordinals, (), tuple(checks))
    equations = []
    for edge in range(len(rows) // 2 - 1):
        send_i, send = rows[2 * edge + 1]
        recv_i, recv = rows[2 * edge + 2]
        prefix = f"{reference.label}:CONTRACT:EXEC_ORDERED:b{send_i}->b{recv_i}"
        fields = [("activity", [send["mult"], "+", recv["mult"]])]
        fields += [
            (name, [send["mult"], "*", [left, "-", right]])
            for name, left, right in zip(
                ("pc", "timestamp"), send["args"], recv["args"], strict=True
            )
        ]
        for name, expression in fields:
            constant = _value(solver, expression)
            if constant is not None and constant != 0:
                checks.append(
                    ExecutionCheck(
                        f"execution:conflicting-{name}:{edge}",
                        expression,
                        Unknown("known nonzero contract field", "execution-conflict"),
                        f"{prefix}; the reference already fixes this field difference to {constant}",
                    )
                )
            equations.append((expression, f"{prefix}:{name}"))
    if not all(c.satisfied for c in checks):
        equations = []
    return ExecutionContext(
        ORDERED_MODEL if ordered_trace else None,
        ordinals,
        tuple(equations),
        tuple(checks),
    )


def checked_execution_aliases(
    solver: PolySolver, circuit: Circuit, *, preserve_hint_counters: bool = True
) -> tuple[ExecutionAlias, ...]:
    """Try useful link aliases; every equation goes through add_solved_all.

    This may be run on the reference or the candidate. A proposed receive
    field is used only if it is a declared variable and its proposed value
    uses declared variables. Gated/unsupported equalities simply remain
    unknown. Normalization adds no premise or model assumption.
    """
    declared = {solver.table.name(v) for v in solver.declared}
    rows = [
        (i, bi)
        for i, bi in enumerate(circuit.bus_interactions)
        if bi["id"] == EXECUTION_BRIDGE
    ]
    if len(rows) % 2 or any(len(bi.get("args", [])) != 2 for _, bi in rows):
        return ()
    proposals = []
    for edge in range(len(rows) // 2 - 1):
        send_i, send = rows[2 * edge + 1]
        recv_i, recv = rows[2 * edge + 2]
        for field, value, column in zip(
            ("pc", "timestamp"), send["args"], recv["args"], strict=True
        ):
            if (
                isinstance(column, str)
                and column in declared
                and variables(value) <= declared
            ):
                proposals.append(
                    (
                        column,
                        value,
                        f"{circuit.label}:checked-execution-alias:b{send_i}->b{recv_i}:{field}",
                    )
                )
    if not proposals:
        return ()
    counters = (
        "solved_accepted",
        "solved_agreed",
        "solved_rejected",
        "solved_rechecks",
        "solved_on_retry",
    )
    old = {name: getattr(solver, name) for name in counters}
    verdicts = solver.add_solved_all(proposals)
    if preserve_hint_counters:
        for name, value in old.items():
            setattr(solver, name, value)
        # Keep auxiliary proof records: their non-HINT tags are filtered out
        # by the reporting client, and later solved tags can be traced back
        # through these Implied verdicts to the actual contract premises.
    return tuple(
        ExecutionAlias(x, value, tag, verdict)
        for (x, value, tag), verdict in zip(proposals, verdicts, strict=True)
    )
