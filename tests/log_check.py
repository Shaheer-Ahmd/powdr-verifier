"""Checks that a PolySolver's log matches its store, for the tests' conftest.

Every record must point at a log entry whose fact is what the record holds.
Its leaves must be the caller's facts (Input), internal names (Name) or
rules not converted yet (Hole), and inside a fork also the fork's
assumptions (Assume); never a query's definitions (Def). An answer of
implies must have, as its proof's fact, the goal exactly as asked.
"""

from __future__ import annotations

from src.polysolver import poly as P
from src.polysolver.proof import EqZero, Gated, InDomain, NonZero, OneHot, Written


def check_log(s) -> None:
    log = s.log
    allowed = {"Input", "Name", "Hole"} if s._i_depth == 0 else {"Input", "Name", "Hole", "Assume"}

    def rests_well(entry: int, what: str) -> None:
        kinds = {log[j].rule for j in log.leaves(entry)}
        assert kinds <= allowed, f"{what}: rests on {sorted(kinds - allowed)}"

    def check(entry: int, fact, what: str) -> None:
        assert log[entry].fact == fact, f"{what}: entry {entry} says {log[entry].fact}, store {fact}"
        rests_well(entry, what)

    def var(v):
        return P.freeze(P.var_poly(v))

    for i, prem in enumerate(s._premises):
        assert isinstance(log[prem.entry].fact, EqZero), f"premise {i}"
        assert log[prem.entry].data.get("tag") == prem.tag or log[prem.entry].rule == "Hole"
        rests_well(prem.entry, f"premise {i}")
    for v, d in s._domains.items():
        check(d.entry, InDomain(var(v), d.lo, d.hi, d.values), f"domain of {s.table.name(v)}")
    for x, value in s._solved.items():
        fact = EqZero(P.freeze(P.add(P.var_poly(x), value, s.p, -1)))
        check(s._solved_entry[x], fact, f"solved {s.table.name(x)}")
    for e, _, entry in s._nonzero:
        check(entry, NonZero(P.freeze(e)), "non-zero entry")
    for i, entry in s._group_entry.items():
        fact = log[entry].fact
        assert isinstance(fact, OneHot), f"group {i}"
        assert all(i in s._group_index[x] for x in fact.xs), f"group {i}"
    for gr in s._gated:
        check(gr.entry, Gated(Written.of(gr.gate), Written.of(gr.e), gr.lo, gr.hi), f"gated {gr.tag}")
    for i, e in log._entries.items():
        if e.rule == "Rewrite":  # one replaced variable for each equation premise
            assert len(e.data["replace"].vs) == len(e.premises) - 1, f"Rewrite {i}: {e.data}"


def check_answer(s, q, verdict) -> None:
    """An implies answer: its proof, if it has one, ends in q = 0 as asked."""
    proof = s.proof_of(verdict)
    if proof is None:
        return
    assert s.log[proof].fact == EqZero(Written.of(q)), f"answer to {q!r} proves {s.log[proof].fact}"
    kinds = {s.log[j].rule for j in s.log.leaves(proof)}
    assert kinds <= {"Input", "Name", "Hole", "Def", "Assume"}, kinds
