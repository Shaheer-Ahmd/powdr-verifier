"""Checks that a PolySolver's log matches its store, for the tests' conftest.

Every record must point at a log entry whose fact is what the record holds,
and whose leaves carry exactly the record's tags. A solver that is not a
fork must hold no record that rests on a definition or an assumption.
"""

from __future__ import annotations

from src.polysolver import poly as P
from src.polysolver.proof import EqZero, Gated, InDomain, NonZero, OneHot, Written


def leaf_tags(log, i: int) -> set[str]:
    """The tags of the leaves entry ``i`` rests on."""
    out: set[str] = set()
    for j in log.leaves(i):
        data = log[j].data
        if "tag" in data:
            out.add(data["tag"])
        out.update(data.get("tags", ()))
    return out


def check_log(s) -> None:
    log, p = s.log, s.p
    top = s._i_depth == 0

    def check(entry: int, fact, tags, what: str) -> None:
        assert log[entry].fact == fact, f"{what}: entry {entry} says {log[entry].fact}, store {fact}"
        assert leaf_tags(log, entry) == set(tags), (
            f"{what}: leaves carry {sorted(leaf_tags(log, entry))}, tags {sorted(set(tags))}"
        )
        if top:
            assert not log.scope(entry), f"{what}: rests on {sorted(log.scope(entry))}"

    def var(v):
        return P.freeze(P.var_poly(v))

    for i, prem in enumerate(s._premises):
        assert isinstance(log[prem.entry].fact, EqZero), f"premise {i}"
        assert leaf_tags(log, prem.entry) == {prem.tag, *prem.basis}, f"premise {i}"
        if top:
            assert not log.scope(prem.entry), f"premise {i}"
    for v, d in s._domains.items():
        check(d.entry, InDomain(var(v), d.lo, d.hi, d.values), d.tags, f"domain of {s.table.name(v)}")
    for x, value in s._solved.items():
        fact = EqZero(P.freeze(P.add(P.var_poly(x), value, p, -1)))
        check(s._solved_entry[x], fact, s._solved_tag[x], f"solved {s.table.name(x)}")
    for e, tags, entry in s._nonzero:
        check(entry, NonZero(P.freeze(e)), tags, "non-zero entry")
    for i, entry in s._group_entry.items():
        fact = log[entry].fact
        assert isinstance(fact, OneHot), f"group {i}"
        assert all(i in s._group_index[x] for x in fact.xs), f"group {i}"
    for gr in s._gated:
        fact = Gated(Written.of(gr.gate), Written.of(gr.e), gr.lo, gr.hi)
        check(gr.entry, fact, (gr.tag,), f"gated range {gr.tag}")
