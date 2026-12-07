"""Certificates: the steps behind one solver run's answers, as JSON.

A certificate holds the answers a caller names and every log entry
(proof.py) their proofs rest on, each entry once, however many answers
share it. Entries are listed by increasing id, so every premise comes
before the entries that read it. An answer's goal is the fact of its
proof entry: e = 0, a range 0 <= e <= hi, or an AnyOf of such goals (a
conjunction of several goals is AnyOf with one option), with e as the
caller wrote it. Format, version 2:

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
         | {"kind": "onehot", "xs": [i, ...]}            one x_i is 1, the others 0
         | {"kind": "gated", "g": term, "e": term, "lo": int, "hi": int}
                                                         g != 0 => lo <= [[e]] <= hi
         | {"kind": "anyof", "options": [[fact, ...], ...]}
         | {"kind": "bottom"}
         | {"kind": "case", "f": i, "c": term, "a": branch, "b": branch}
                                                         f := (c = 0 ? a : b)
    branch = term | {"c": term, "a": branch, "b": branch}
                                                         a polynomial, or (c = 0 ? a : b)
    term = poly | {"written": expr}                      expanded, or an expression over names
    poly = [[coeff, [[i, exp], ...]], ...]               coeff * prod x_i^exp, summed

A name in an expression is listed in "variables" too, when the solver knows
it, so that "fresh" and "inverses" say what an internal name or an inverse
written there stands for.

[[e]] is e's value as an integer in [0, p). N(e) is the integer value of an
affine e: its constant plus each coefficient times [[x_i]], every
coefficient read as its signed value, the integer in (-p/2, p/2) congruent
to it.

``rule`` is a rule of proof.RULES or a leaf kind of proof.LEAVES. ``data``
holds the witness that makes checking a step a computation, and for a leaf
what names it: "tag" (Input, Name, Def, Assume), or "site" and "tags"
(Hole). Variables in data are indices into "variables", and polynomials
are written as in facts. Premises are in the order the rule lists them.
A Name leaf is r - e = 0 for an internal name r of e; a Define above it
discharges it, so that an answer rests only on Input and Def leaves. A
Def leaf is one of the query's definitions: f - t = 0 for f := t, or a
"case" fact for a Case. f := n/d is the Case (d = 0 ? 0 : n * inv / c),
with c the coefficient of d's term that a zero key makes 1, and inv the
variable that "inverses" gives as the inverse of d / c. An Assume leaf is
a case's assumption; a Split or Cases discharges it, and it holds nowhere
else. A leaf a Split or Cases discharges is listed among the entries,
whether or not a premise reaches it.
The data of each rule the solver records so far:
- Define: "r": i, the internal name, and "discharges": [id], its Name
  leaf r - e = 0: the one premise, of the conclusion's fact, may rest on
  that leaf, which the Define discharges; r is not in e, nor in the
  conclusion, nor in any other leaf the premise rests on that nothing
  below discharges;
- AnyOf: "i", the index of the option whose facts the premises are, in
  its order;
- Split: "discharges": [id_0, id_1], the Assume leaves c = 0 and c != 0
  (one polynomial c), one per premise in that order: premise i, of the
  conclusion's fact, may rest on leaf id_i, which the Split discharges;
- Cases: "vars": [i, ...], the variables V; "cases": [[a_1, ...], ...],
  each case a its values, in the order of "vars"; "discharges":
  [[id, ...], ...], per case the Assume leaves v - a(v) = 0, one per
  variable of V in that order. The premises are the constraints C (facts
  e = 0, each e over V), then one set premise v in D_v per variable of V
  in its order, then one premise per case, in the order of "cases", whose
  fact is the conclusion's: it may rest on its own case's leaves, which
  the Cases discharges. The number of constraints is what is left of the
  premises. "cases" is cases(V, C), in the order of the product of the
  D_v with each D_v ascending: every assignment of a value of D_v to each
  v that makes every e of C 0 mod p, and no other;
- UnitCancel: "inverses": [i, ...], the variable whose inverse each d != 0
  premise's polynomial d is ("inverses" above), in order, and
  "cofactors": [h, ...], one per d: with q the conclusion's polynomial and
  q' the last premise's, (prod d)*q - q' = sum h*(d*i - 1);
- Rewrite: "x": i, the variable that the first premise, x - t = 0,
  replaces; the second premise and the conclusion agree once x is
  replaced by t in both;
- Match: "c", with the conclusion's polynomial c times the premise's;
- Roots: "c" and "factors": [[a, b], ...], the premise's polynomial being
  c times the product of the a*x + b;
- Invert: "a" and "b", the premise being a*y + b in D;
- NonzeroInterval: "j", with j*p < L and H < (j + 1)*p for the premise
  L <= N(G) <= H;
- NoWrap: "c": [c_1, ...] and "d": [d_1, ...], field values, one per
  range premise lo_i <= a_i <= hi_i and per integer range premise
  A_k <= N(L_k) <= B_k, in their order; "G": poly; "T": the index of T
  among a_1, ..., L_1, ... (the a_i first); "bound": the integer
  sum c_i*hi_i + sum d_k*max(A_k^2, B_k^2), which is below p. The first
  premise's polynomial is G times sum c_i*a_i + sum d_k*L_k^2, and the
  conclusion's G times T;
- Interval: none; its premises are one range per variable of e, in the
  order the variables occur in e's polynomial;
- Reduce: none; its premise L <= N(e) <= H has 0 <= L and H < p;
- IntBound: "x": i and "w", the positive signed value of x's coefficient
  in the first premise N(e) = 0's polynomial e; the second premise's
  polynomial r is e without its term w*x;
- IntervalGroup: "w": [w_1, ...], the signed values of the coefficients
  of the onehot premise's members x_1, ... in the conclusion's e, in the
  onehot fact's order, 0 for a member not in e; the first premise's
  polynomial r is e without the members' terms;
- IntBoundGroup: "w" as for IntervalGroup, for e the first premise's
  (N(e) = 0) polynomial; the second premise's polynomial r is e without
  the members' terms, and the conclusion's member x_i has -w_i outside
  the second premise's [L, H];
- OneHotSelect: "c0" and "w": [w_1, ...], field values: the second
  premise's polynomial is c0 + sum w_i*x_i over the onehot premise's
  members, in its order, 0 for a member not in it; the conclusion's
  member has w_i != -c0;
- Zero, FullRange, Weaken, Hull, Enumerate, Meet, MeetSet, Filter, Pin,
  SumSplit, NonzeroConst, NonzeroMul, Cancel, ExactZero, OneHotSum,
  OneHotLast, ExcludeRoot, ExcludeLow, ExcludeHigh, OpenGate, CaseZero,
  CaseNonzero, Conflict, ExFalso: none, as each is checked from the
  premises' and the conclusion's polynomials (Weaken: the premise's and
  the conclusion's are equal once expanded; SumSplit: the conclusion's
  is the sum of the premises'; NonzeroMul: the product; Cancel: the first
  premise's is the conclusion's times the second's; ExactZero: the two
  premises' are equal once expanded; OneHotSum: the first premise's is the
  sum of the onehot conclusion's members minus 1, and a range
  0 <= x_i <= 1 follows for each, in order; OneHotLast: a set {0} follows
  the onehot premise for each member but the conclusion's, in order;
  Exclude*: the first premise's is x - v; OpenGate: the gated premise's g
  is the second premise's, and the conclusion is its range of e;
  CaseZero: the case premise f := (c = 0 ? a : b), then c = 0, concludes
  f - a = 0 for a polynomial a, else the case fact of f := a; CaseNonzero
  likewise with c != 0 and b; Conflict: e != 0, then e = 0, concludes
  bottom; ExFalso: bottom concludes any fact).
An answer with "proof": null was not proved, or its rules do not record
their steps yet; one whose proof rests on a Hole is incomplete.
"""

from __future__ import annotations

from collections.abc import Collection, Iterable, Mapping

from .expr import variables
from .poly import freeze
from .proof import (
    AnyOf,
    Bottom,
    Case,
    CaseDef,
    EqZero,
    Fact,
    Gated,
    InSet,
    IntRange,
    Log,
    NonZero,
    OneHot,
    Polynomial,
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
    # The Assume leaves a Split or Cases discharges, even one its premise does not reach.
    reached.update(j for i in list(reached) for j in log[i].discharged())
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
        if not isinstance(t, Written):
            return poly(t)
        for name in sorted(variables(t.expr)):
            v = table.find(name)
            if v is not None:
                var(v)
        return {"written": t.expr}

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
        if isinstance(f, OneHot):
            return {"kind": "onehot", "xs": [var(x) for x in f.xs]}
        if isinstance(f, Gated):
            return {"kind": "gated", "g": term(f.g), "e": term(f.e), "lo": f.lo, "hi": f.hi}
        if isinstance(f, AnyOf):
            return {"kind": "anyof", "options": [[fact(g) for g in o] for o in f.options]}
        if isinstance(f, Bottom):
            return {"kind": "bottom"}
        if isinstance(f, CaseDef):
            return {"kind": "case", "f": var(f.f), "c": term(f.c), "a": branch(f.a), "b": branch(f.b)}
        raise TypeError(f"not a fact: {f!r}")

    def branch(b) -> list | dict:
        if isinstance(b, Case):
            return {"c": term(b.c), "a": branch(b.a), "b": branch(b.b)}
        return term(b)

    entries = []
    for i in sorted(reached):
        e = log[i]
        entries.append(
            {
                "id": i,
                "rule": e.rule,
                "premises": list(e.premises),
                "fact": fact(e.fact),
                "data": {k: _json(v, var, poly) for k, v in e.data.items()},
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


def _json(v, var, poly):
    """A data value as JSON: ints, strings, lists of them, variables by index (``var``), polynomials (``poly``)."""
    if v is None or isinstance(v, (bool, int, str)):
        return v
    if isinstance(v, Variable):
        return var(v.v)
    if isinstance(v, Polynomial):
        return poly(v.e)
    if isinstance(v, (list, tuple)):
        return [_json(x, var, poly) for x in v]
    if isinstance(v, (set, frozenset)):
        return sorted(_json(x, var, poly) for x in v)
    if isinstance(v, dict):
        return {str(k): _json(x, var, poly) for k, x in v.items()}
    raise TypeError(f"data value not JSON: {v!r}")
