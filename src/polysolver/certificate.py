"""Certificates: the steps behind one solver run's answers, as JSON.

A certificate holds the answers a caller names and every log entry
(proof.py) their proofs rest on, each entry once, however many answers
share it. Entries are listed by increasing id, so every premise comes
before the entries that read it. An answer's goal is the fact of its
proof entry. Format, version 2:

    {
      "format": "polysolver-certificate",
      "version": 2,
      "p": the prime,
      "variables": [name, ...],     a polynomial's variable i is variables[i]
      "fresh": [i, ...],            internal names, each given by a Name leaf
      "inverses": {"i": poly, ...}, variable i is the inverse of poly where poly != 0
      "entries": [entry, ...],
      "answers": [answer, ...]
    }

    entry  = {"id": int, "rule": str, "premises": [id, ...], "fact": fact, "data": {...}}
    answer = {"name": str, "verdict": "implied" | "unknown", "proof": id | null}

    fact = {"kind": "eq0", "e": term}                    e = 0
         | {"kind": "ne0", "e": term}                    e != 0
         | {"kind": "range", "e": term, "lo": int, "hi": int}
                                                         lo <= [[e]] <= hi
         | {"kind": "set", "e": term, "values": [int, ...]}
                                                         [[e]] in values
         | {"kind": "irange", "e": poly, "L": int, "H": int}
                                                         L <= N(e) <= H
         | {"kind": "in", "e": term, "lo": int, "hi": int, ["values": [int, ...]]}
                                                         lo <= [[e]] <= hi, and [[e]] in values
         | {"kind": "onehot", "xs": [i, ...]}            one x_i is 1, the others 0
         | {"kind": "gated", "g": term, "e": term, "lo": int, "hi": int}
                                                         g != 0 => lo <= [[e]] <= hi
         | {"kind": "anyof", "options": [[fact, ...], ...]}
         | {"kind": "bottom"}
         | {"kind": "case", "f": i, "c": term, "a": term, "b": term}
                                                         f := (c = 0 ? a : b)
    term = poly | {"written": expr}                      expanded, or an expression over names
    poly = [[coeff, [[i, exp], ...]], ...]               coeff * prod x_i^exp, summed

[[e]] is e's value as an integer in [0, p). N(e) is the integer value of an
affine e: its constant plus each coefficient times [[x_i]], every
coefficient read as its signed value, the integer in (-p/2, p/2) congruent
to it. The kind "in" holds a range and a finite set together, as the
solver's domains still do; it goes once ranges and sets are kept apart.

``rule`` is a rule of proof.RULES or a leaf kind of proof.LEAVES. ``data``
holds the witness that makes checking a step a computation, and for a leaf
what names it: "tag" (Input, Name, Def, Assume), or "site" and "tags"
(Hole). Variables in data are indices into "variables", as in polynomials.
The data of each rule the solver records so far:
- Rewrite: "x": i, the variable that the first premise, x - t = 0,
  replaces; the second premise and the conclusion agree once x is
  replaced by t in both;
- Match: "c", with the conclusion's polynomial c times the premise's;
- Roots: "c" and "factors": [[a, b], ...], the premise's polynomial being
  c times the product of the a*x + b;
- Invert: "a" and "b", the premise being a*y + b in D;
- Pin, Meet, Zero: none.
An answer with "proof": null was not proved, or its rules do not record
their steps yet; one whose proof rests on a Hole is incomplete.
"""

from __future__ import annotations

from collections.abc import Collection, Iterable, Mapping

from .poly import freeze
from .proof import (
    AnyOf,
    Bottom,
    CaseDef,
    EqZero,
    Fact,
    Gated,
    InDomain,
    InSet,
    IntRange,
    Log,
    NonZero,
    OneHot,
    Range,
    Variable,
    Written,
)
from .table import Var, VarTable

FORMAT = "polysolver-certificate"
VERSION = 2


def encode(
    log: Log,
    table: VarTable,
    p: int,
    answers: Iterable[tuple[str, str, int | None]],
    fresh: Collection[Var] = (),
    inverse_of: Mapping[Var, dict] | None = None,
) -> dict:
    """The certificate of ``answers``: (name, verdict, proof entry id or None) each.

    ``fresh`` and ``inverse_of`` say which variables are internal names and
    inverse atoms; only those the entries mention are listed.
    """
    answers = list(answers)
    reached: set[int] = set()
    for _, _, root in answers:
        if root is not None:
            reached.update(log.reach(root))
    index: dict[Var, int] = {}
    order: list[Var] = []  # the variables in index order

    def var(v: Var) -> int:
        i = index.get(v)
        if i is None:
            i = index[v] = len(order)
            order.append(v)
        return i

    def poly(t) -> list:
        return [[c, [[var(v), e] for v, e in m]] for m, c in t]

    def term(t) -> list | dict:
        return {"written": t.expr} if isinstance(t, Written) else poly(t)

    def fact(f: Fact) -> dict:
        if isinstance(f, EqZero):
            return {"kind": "eq0", "e": term(f.e)}
        if isinstance(f, NonZero):
            return {"kind": "ne0", "e": term(f.e)}
        if isinstance(f, Range):
            return {"kind": "range", "e": term(f.e), "lo": f.lo, "hi": f.hi}
        if isinstance(f, InSet):
            return {"kind": "set", "e": term(f.e), "values": sorted(f.values)}
        if isinstance(f, IntRange):
            return {"kind": "irange", "e": poly(f.e), "L": f.L, "H": f.H}
        if isinstance(f, InDomain):
            out = {"kind": "in", "e": term(f.e), "lo": f.lo, "hi": f.hi}
            if f.values is not None:
                out["values"] = sorted(f.values)
            return out
        if isinstance(f, OneHot):
            return {"kind": "onehot", "xs": [var(x) for x in f.xs]}
        if isinstance(f, Gated):
            return {"kind": "gated", "g": term(f.g), "e": term(f.e), "lo": f.lo, "hi": f.hi}
        if isinstance(f, AnyOf):
            return {"kind": "anyof", "options": [[fact(g) for g in o] for o in f.options]}
        if isinstance(f, Bottom):
            return {"kind": "bottom"}
        if isinstance(f, CaseDef):
            return {"kind": "case", "f": var(f.f), "c": term(f.c), "a": term(f.a), "b": term(f.b)}
        raise TypeError(f"not a fact: {f!r}")

    entries = []
    for i in sorted(reached):
        e = log[i]
        entries.append(
            {
                "id": i,
                "rule": e.rule,
                "premises": list(e.premises),
                "fact": fact(e.fact),
                "data": {k: _json(v, var) for k, v in e.data.items()},
            }
        )
    # An inverse's polynomial may mention variables not seen yet; they are
    # appended to ``order`` and looked at in turn.
    inverses: dict[str, list] = {}
    atoms = inverse_of or {}
    i = 0
    while i < len(order):
        if order[i] in atoms:
            inverses[str(i)] = poly(freeze(atoms[order[i]]))
        i += 1
    return {
        "format": FORMAT,
        "version": VERSION,
        "p": p,
        "variables": [table.name(v) for v in order],
        "fresh": [i for i, v in enumerate(order) if v in fresh],
        "inverses": inverses,
        "entries": entries,
        "answers": [
            {"name": name, "verdict": verdict, "proof": root} for name, verdict, root in answers
        ],
    }


def _json(v, var):
    """A data value as JSON: ints, strings, lists of them, and variables by index (``var``)."""
    if v is None or isinstance(v, (bool, int, str)):
        return v
    if isinstance(v, Variable):
        return var(v.v)
    if isinstance(v, (list, tuple)):
        return [_json(x, var) for x in v]
    if isinstance(v, (set, frozenset)):
        return sorted(_json(x, var) for x in v)
    if isinstance(v, dict):
        return {str(k): _json(x, var) for k, x in v.items()}
    raise TypeError(f"data value not JSON: {v!r}")
