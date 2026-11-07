"""Opt-in reference consequences of the standard RV32 zero-register contract.

This is an explicitly selected architectural/legacy contract, not a generic OpenVM
memory fact. The old verifier asserts the same conditional in
src/bus_interactions/openvm_memory.py:189-196. Neither local algebra nor a
ProgramTable proves that register-space byte addresses 0..3 stay zero for
an arbitrary VM configuration. The caller must explicitly grant that
standard-RV32 invariant before any consequence is added.
"""

from __future__ import annotations

from dataclasses import dataclass

from src.polysolver import Implied, PolySolver
from src.redesign.circuit import Circuit


@dataclass(frozen=True)
class ZeroRegisterFact:
    ordinal: int
    data_slots: tuple[int, ...]
    guards: tuple[Implied, ...]
    tag: str


def add_zero_register_facts(
    solver: PolySolver,
    reference: Circuit,
    activated: set[int],
    *,
    assume_rv32_zero_register: bool = False,
) -> list[ZeroRegisterFact]:
    """Add only guarded, four-byte reference reads under an explicit contract.

    Names and powdr hints are never interpreted. The solver must prove
    multiplicity=-1, address space=1 and pointer=0. An aggregate read wider
    than four bytes would include later registers and is deliberately
    excluded. Calls may repeat after propagation; each reference ordinal
    is activated once. The generic polynomial solver receives only the
    resulting zero polynomials and their source/assumption tags.
    """
    if not assume_rv32_zero_register:
        return []
    facts = []
    for i, bi in enumerate(reference.bus_interactions):
        if i in activated or bi["id"] != 1 or len(bi["args"]) != 7:
            continue
        tests = ((bi["mult"], solver.p - 1), (bi["args"][0], 1), (bi["args"][1], 0))
        # This screen proposes rows only. Every surviving guard is checked
        # independently below, including ones with constant normal forms.
        mismatch = False
        for expression, expected in tests:
            nf = solver.normal_form(expression)
            value = (
                0
                if nf == ()
                else nf[0][1]
                if nf is not None and len(nf) == 1 and nf[0][0] == ()
                else None
            )
            if value is not None and value != expected:
                mismatch = True
                break
        if mismatch:
            continue
        proofs = tuple(solver.implies_equal(e, value) for e, value in tests)
        if not all(isinstance(v, Implied) for v in proofs):
            continue
        activated.add(i)
        slots = tuple(j for j in range(2, 6) if solver.normal_form(bi["args"][j]) != ())
        if not slots:
            continue
        sources = sorted(
            {t for v in proofs for t in (*v.premises, *v.solved, *v.ranges)}
        )
        tag = f"{reference.label}:ASSUMPTION:RV32_ZERO_REGISTER:b{i}"
        if sources:
            tag += ":guards=" + ",".join(sources)
        for j in slots:
            solver.add_premise(bi["args"][j], f"{tag}:a{j}")
        facts.append(ZeroRegisterFact(i, slots, proofs, tag))
    return facts
