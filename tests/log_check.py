"""Checks that a PolySolver's log matches its store, for the tests' conftest.

Every record must point at a log entry whose fact is what the record holds:
a variable's range and its finite set are two records, and with a set the
range is the set's least and greatest values.
Its leaves must be the caller's facts (Input), internal names (Name) or
rules not converted yet (Hole), and the assumptions (Assume) of a fork it
is in, or of a case a Cases below it discharges; never a query's
definitions (Def). Every Rewrite must
be one: one equation x - t = 0, then the fact it rewrites, and a conclusion
that agrees with that fact once x is replaced by t. Every other rule's
entry must have its premises' kinds, in their order, and its
conclusion's, and be what its rule gives from them (check_shape): its
integers, sets and data, and its polynomials once expanded (one e for the
range and set rules, Match's c * e', SumSplit's sum, the products of
NonzeroMul and Cancel, Roots' c * prod (a*x + b) in the conclusion's
variable, NoWrap's G * (sum c_i * a_i + sum d_k * L_k^2) and G * T, and
so on). No internal name may stand for two
expressions among a solver and its forks (check_names). An answer of
implies, bounded or entails must have, as its proof's fact, the goal
exactly as asked, and rest only on the caller's facts and the query's
definitions (Input and Def leaves): Define discharged every internal name,
and a Split or Cases every assumption; in a fork, its own assumptions and
the names they mention may be left (check_answer). Rule I's, U's, the
answers' and the contradictions' entries are checked in full (they are
few): Split, CaseZero, CaseNonzero, UnitCancel, Conflict, ExFalso, Define
and AnyOf; so is Cases, whose list of cases is found again from its
constraints and sets. An Assume leaf may be in the log of a solver that
is no fork only as an assumption a Split or Cases discharges, and an
answer or a record there rests on no Assume leaf that none below it
discharged.
"""

from __future__ import annotations

import itertools

from src.polysolver import AnyOf as AnyOfGoal
from src.polysolver import Bounded, Zero
from src.polysolver import poly as P
from src.polysolver.proof import (
    AnyOf,
    Bottom,
    Case,
    CaseDef,
    EqZero,
    Gated,
    InSet,
    IntRange,
    NonZero,
    OneHot,
    Polynomial,
    Range,
    Variable,
    Written,
)

# A bound on the terms of the polynomials a Rewrite is checked with: far above
# what any test's facts reach, so that the check never gives up.
_CHECK_LIMIT = 1 << 20


def check_log(s) -> None:
    log = s.log

    def rests_well(entry: int, what: str) -> None:
        kinds = {log[j].rule for j in log.leaves(entry)}
        assert kinds <= {"Input", "Name", "Hole", "Assume"}, f"{what}: rests on {sorted(kinds)}"
        if s._i_depth == 0:  # a fork's assumptions hold there; elsewhere only a case's, discharged
            left = [j for j in log.scope(entry) if log[j].rule == "Assume"]
            assert not left, f"{what}: rests on assumptions {left} nothing discharges"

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
        name = s.table.name(v)
        check(d.range_entry, Range(var(v), d.lo, d.hi), f"range of {name}")
        if d.values is None:
            assert d.set_entry is None, f"{name} has no set, but a set entry"
        else:
            check(d.set_entry, InSet(var(v), d.values), f"set of {name}")
            assert (d.lo, d.hi) == (min(d.values), max(d.values)), f"range of {name} is not its set's"
    for x, value in s._solved.items():
        fact = EqZero(P.freeze(P.add(P.var_poly(x), value, s.p, -1)))
        check(s._solved_entry[x], fact, f"solved {s.table.name(x)}")
    for e, _, entry in s._nonzero:
        check(entry, NonZero(P.freeze(e)), "non-zero entry")
    for i, entry in s._group_entry.items():
        fact = log[entry].fact
        assert isinstance(fact, OneHot), f"group {i}"
        assert all(i in s._group_index[x] for x in fact.xs), f"group {i}"
        rests_well(entry, f"group {i}")
    for gr in s._gated:
        check(gr.entry, Gated(Written.of(gr.gate), Written.of(gr.e), gr.lo, gr.hi), f"gated {gr.tag}")
    discharged = set()
    for i, e in log._entries.items():
        if e.rule == "Rewrite":
            check_rewrite(s, i)
        elif e.rule in _SHAPES:
            check_shape(s, i)
        discharged.update(e.discharged())
    if s._i_depth == 0:
        # An Assume leaf is here only as a case's assumption: a Split's or a Cases'.
        assumed = {i for i, e in log._entries.items() if e.rule == "Assume"}
        assert assumed <= discharged, f"Assume leaves {sorted(assumed - discharged)} no Split or Cases discharges"


# Rule -> (the premises' fact kinds, the conclusion's); None: their number varies, and the
# rule's own check below reads them.
_SHAPES = {
    "Zero": ((), EqZero),
    "Match": ((EqZero,), EqZero),
    "SumSplit": (None, EqZero),
    "FullRange": ((), Range),
    "Hull": ((InSet,), Range),
    "Enumerate": ((Range,), InSet),
    "Meet": ((Range, Range), Range),
    "MeetSet": ((InSet, InSet), InSet),
    "Filter": ((InSet, Range), InSet),
    "Pin": ((InSet,), EqZero),
    "Invert": ((InSet,), InSet),
    "Cancel": ((EqZero, NonZero), EqZero),
    "NonzeroConst": ((), NonZero),
    "NonzeroMul": ((NonZero, NonZero), NonZero),
    "NonzeroInterval": ((IntRange,), NonZero),
    "Interval": (None, IntRange),
    "NoWrap": (None, EqZero),
    "ExactZero": ((EqZero, IntRange), IntRange),
    "Reduce": ((IntRange,), Range),
    "IntBound": ((IntRange, IntRange), Range),
    "Roots": ((EqZero,), InSet),
    "Weaken": ((Range,), Range),
    "OneHotSum": (None, OneHot),
    "IntervalGroup": ((IntRange, OneHot), IntRange),
    "IntBoundGroup": ((IntRange, IntRange, OneHot), InSet),
    "OneHotSelect": ((OneHot, EqZero), InSet),
    "OneHotLast": (None, InSet),
    "ExcludeRoot": ((NonZero, InSet), InSet),
    "ExcludeLow": ((NonZero, Range), Range),
    "ExcludeHigh": ((NonZero, Range), Range),
    "OpenGate": ((Gated, NonZero), Range),
    "Split": (None, object),
    "Cases": (None, object),
    "CaseZero": ((CaseDef, EqZero), object),
    "CaseNonzero": ((CaseDef, NonZero), object),
    "UnitCancel": (None, EqZero),
    "Conflict": ((NonZero, EqZero), Bottom),
    "EmptySet": ((InSet,), Bottom),
    "EmptyRange": ((Range,), Bottom),
    "ExFalso": ((Bottom,), object),
    "Define": (None, object),
    "AnyOf": (None, AnyOf),
}


def check_shape(s, i: int) -> None:
    """Entry i has its rule's premise kinds, in order, and conclusion kind, and its rule gives its conclusion from its premises and data."""
    log, p = s.log, s.p

    def var(v):
        return P.freeze(P.var_poly(v))

    e = log[i]
    facts = [log[j].fact for j in e.premises]
    kinds, concl = _SHAPES[e.rule]
    assert isinstance(e.fact, concl), f"{e.rule} {i}: concludes {e.fact}"
    if kinds is not None:
        assert tuple(type(f) for f in facts) == kinds, f"{e.rule} {i}: premises {facts}"
    if e.rule == "Zero":
        assert not _expand(s, e.fact.e), f"Zero {i}: {e.fact} is not 0 = 0"
    elif e.rule == "Match":
        # e' = 0 gives e = 0 for e = c * e'.
        c = e.data.get("c")
        assert isinstance(c, int), f"Match {i}: data {e.data}"
        want = P.scale(_expand(s, facts[0].e), c, p)
        assert _expand(s, e.fact.e) == want, f"Match {i}: {e.fact} is not {c} times {facts[0]}"
    elif e.rule == "SumSplit":
        # G * t_1 = 0, ..., G * t_n = 0 give their sum = 0.
        assert facts and all(isinstance(f, EqZero) for f in facts), f"SumSplit {i}: premises {facts}"
        total: P.Poly = {}
        for f in facts:
            total = P.add(total, _expand(s, f.e), p)
        assert _expand(s, e.fact.e) == total, f"SumSplit {i}: {e.fact} is not the sum of {facts}"
    elif e.rule == "FullRange":
        assert (e.fact.lo, e.fact.hi) == (0, p - 1), f"FullRange {i}: {e.fact}"
    elif e.rule == "Hull":
        # e in D, D not empty, gives min D <= e <= max D.
        (f,) = facts
        assert f.values and _same(s, f.e, e.fact.e), f"Hull {i}: {f} to {e.fact}"
        assert (e.fact.lo, e.fact.hi) == (min(f.values), max(f.values)), f"Hull {i}: {f} to {e.fact}"
    elif e.rule == "Enumerate":
        # lo <= e <= hi gives e in {lo, ..., hi}.
        (f,) = facts
        values = e.fact.values
        assert _same(s, f.e, e.fact.e), f"Enumerate {i}: {f} to {e.fact}"
        assert len(values) == f.hi - f.lo + 1 and all(f.lo <= v <= f.hi for v in values), f"Enumerate {i}: {f}"
    elif e.rule in ("Meet", "MeetSet", "Filter"):
        # Two facts about one e: the range both give (Meet), the values in both sets (MeetSet),
        # the set's values in the range (Filter).
        a, b = facts
        assert _same(s, a.e, e.fact.e) and _same(s, b.e, e.fact.e), f"{e.rule} {i}: {facts} to {e.fact}"
        if e.rule == "Meet":
            want = (max(a.lo, b.lo), min(a.hi, b.hi))
            assert (e.fact.lo, e.fact.hi) == want, f"Meet {i}: {facts} to {e.fact}"
        elif e.rule == "MeetSet":
            assert e.fact.values == a.values & b.values, f"MeetSet {i}: {facts} to {e.fact}"
        else:
            kept = frozenset(v for v in a.values if b.lo <= v <= b.hi)
            assert e.fact.values == kept, f"Filter {i}: {facts} to {e.fact}"
    elif e.rule == "Pin":
        # e in {v} gives e - v = 0.
        (f,) = facts
        assert len(f.values) == 1, f"Pin {i}: {f}"
        (v,) = f.values
        want = P.add(_expand(s, f.e), P.const(v, p), p, -1)
        assert _expand(s, e.fact.e) == want, f"Pin {i}: {f} to {e.fact}"
    elif e.rule == "Invert":
        # a * y + b in D, a != 0, gives y in a^-1 * (D - b).
        (f,) = facts
        a, b = e.data["a"], e.data["b"]
        y = _variable(s, e.fact.e)
        assert a % p and y is not None, f"Invert {i}: data {e.data}, {e.fact}"
        want = P.add(P.scale(P.var_poly(y), a, p), P.const(b, p), p)
        assert _expand(s, f.e) == want, f"Invert {i}: {f} is not {a} * y + {b}"
        inv = pow(a, p - 2, p)
        assert e.fact.values == frozenset(inv * (v - b) % p for v in f.values), f"Invert {i}: {f} to {e.fact}"
    elif e.rule == "NonzeroMul":
        # a != 0 and b != 0 give a * b != 0.
        a, b = facts
        want = P.mul(_expand(s, a.e), _expand(s, b.e), p, _CHECK_LIMIT)
        assert _expand(s, e.fact.e) == want, f"NonzeroMul {i}: {e.fact} is not the product of {facts}"
    elif e.rule == "Cancel":
        # F * G = 0 and G != 0 give F = 0.
        zero, nonzero = facts
        want = P.mul(_expand(s, e.fact.e), _expand(s, nonzero.e), p, _CHECK_LIMIT)
        assert _expand(s, zero.e) == want, f"Cancel {i}: {zero} is not {e.fact} times {nonzero}"
    elif e.rule == "NonzeroConst":
        c = dict(e.fact.e)
        assert c.keys() == {()} and c[()] % p, f"NonzeroConst {i}: {e.fact}"
    elif e.rule == "NonzeroInterval":
        (f,) = facts
        j = e.data["j"]
        assert f.e == e.fact.e and j * p < f.L and f.H < (j + 1) * p, f"NonzeroInterval {i}"
    elif e.rule == "Interval":
        # One range per variable of e, in e's order, and the bounds from them.
        lo = hi = 0
        xs = [m for m, _ in e.fact.e if m]
        assert len(facts) == len(xs), f"Interval {i}: {len(facts)} ranges for {len(xs)} variables"
        ranges = iter(facts)
        for m, c in e.fact.e:
            w = c - p if c > p // 2 else c
            if m:
                r = next(ranges)
                assert isinstance(r, Range) and r.e == ((m, 1),), f"Interval {i}: premise {r}"
                lo, hi = lo + min(w * r.lo, w * r.hi), hi + max(w * r.lo, w * r.hi)
            else:
                lo, hi = lo + w, hi + w
        assert (lo, hi) == (e.fact.L, e.fact.H), f"Interval {i}: [{lo}, {hi}], says {e.fact}"
    elif e.rule == "NoWrap":
        # G * e = 0, a range for each a_i (c), an integer range for each L_k
        # (d), and the bound from them below p.
        c, d, t, g = e.data["c"], e.data["d"], e.data["T"], e.data["G"]
        n, m = len(c), len(d)
        assert len(facts) == 1 + n + m and isinstance(facts[0], EqZero), f"NoWrap {i}: premises {facts}"
        assert all(isinstance(f, Range) for f in facts[1 : 1 + n]), f"NoWrap {i}: premises {facts}"
        assert all(isinstance(f, IntRange) for f in facts[1 + n :]), f"NoWrap {i}: premises {facts}"
        assert all(0 < x < p for x in (*c, *d)) and 0 <= t < n + m and isinstance(g, Polynomial)
        bound = sum(x * f.hi for x, f in zip(c, facts[1 : 1 + n], strict=True))
        bound += sum(x * max(f.L**2, f.H**2) for x, f in zip(d, facts[1 + n :], strict=True))
        assert bound == e.data["bound"] < p, f"NoWrap {i}: bound {bound}, data {e.data}"
        # The first premise's polynomial is G * (sum c_i * a_i + sum d_k * L_k^2), each L_k
        # affine, and the conclusion's G * T, T the a_i or L_k numbered t.
        g = dict(g.e)
        terms = [_expand(s, f.e) for f in facts[1 : 1 + n]] + [dict(f.e) for f in facts[1 + n :]]
        affine = all(len(mono) <= 1 and all(k == 1 for _, k in mono) for L in terms[n:] for mono in L)
        assert affine, f"NoWrap {i}: an L_k of {facts[1 + n :]} is not affine"
        total: P.Poly = {}
        for x, a in zip(c, terms[:n], strict=True):
            total = P.add(total, P.scale(a, x, p), p)
        for x, L in zip(d, terms[n:], strict=True):
            total = P.add(total, P.scale(P.mul(L, L, p, _CHECK_LIMIT), x, p), p)
        whole = P.mul(g, total, p, _CHECK_LIMIT)
        assert _expand(s, facts[0].e) == whole, f"NoWrap {i}: {facts[0]} is not G times the sum"
        assert _expand(s, e.fact.e) == P.mul(g, terms[t], p, _CHECK_LIMIT), f"NoWrap {i}: {e.fact} is not G * T"
    elif e.rule == "ExactZero":
        # e = 0 and L <= N(e) <= H inside (-p, p) give N(e) = 0.
        eq, f = facts
        assert e.fact == IntRange(f.e, 0, 0) and -p < f.L and f.H < p, f"ExactZero {i}: {f}"
        assert _expand(s, eq.e) == dict(f.e), f"ExactZero {i}: {eq} and {f} differ"
    elif e.rule == "Reduce":
        # L <= N(e) <= H between j*p and (j + 1)*p gives L - j*p <= e <= H - j*p.
        (f,) = facts
        j = e.data["j"]
        assert j * p <= f.L and f.H < (j + 1) * p, f"Reduce {i}: j = {j} for {f}"
        assert e.fact == Range(f.e, f.L - j * p, f.H - j * p), f"Reduce {i}: {f} gives {e.fact}"
    elif e.rule == "IntBound":
        # N(e) = 0 with e = w*x + r, and L <= N(r) <= H: x in [ceil(-H/w), floor(-L/w)], within [0, p).
        zero, rest = facts
        x, w = e.data["x"], e.data["w"]
        assert isinstance(x, Variable) and isinstance(w, int) and w > 0, f"IntBound {i}: data {e.data}"
        assert (zero.L, zero.H) == (0, 0), f"IntBound {i}: {zero} is not N(e) = 0"
        r = dict(zero.e)
        c = r.pop(((x.v, 1),), 0)
        assert (c - p if c > p // 2 else c) == w and r == dict(rest.e), f"IntBound {i}: {zero}, {rest}"
        lo, hi = max(0, -(rest.H // w)), min(p - 1, -rest.L // w)
        assert e.fact == Range(((((x.v, 1),), 1),), lo, hi), f"IntBound {i}: {e.fact}, not [{lo}, {hi}]"
    elif e.rule == "Roots":
        # F = 0 with F = c * prod (a*x + b), c and each a nonzero, gives x in {-b/a}.
        c, factors = e.data["c"], e.data["factors"]
        assert c % p and all(a % p for a, _ in factors), f"Roots {i}: data {e.data}"
        x = _variable(s, e.fact.e)
        assert x is not None, f"Roots {i}: {e.fact} is not about a variable"
        product = P.const(c, p)
        for a, b in factors:
            product = P.mul(product, P.add(P.scale(P.var_poly(x), a, p), P.const(b, p), p), p, _CHECK_LIMIT)
        assert _expand(s, facts[0].e) == product, f"Roots {i}: {facts[0]} is not c * prod (a*x + b), {e.data}"
        roots = frozenset(-b * pow(a, p - 2, p) % p for a, b in factors)
        assert e.fact.values == roots, f"Roots {i}: {e.fact}, roots {sorted(roots)}"
    elif e.rule == "Weaken":
        (f,) = facts
        assert e.fact.lo <= f.lo and f.hi <= e.fact.hi, f"Weaken {i}: {f} to {e.fact}"
        assert f.e == e.fact.e or _expand(s, f.e) == _expand(s, e.fact.e), f"Weaken {i}: {f} to {e.fact}"
    elif e.rule == "OneHotSum":
        # x_1 + ... + x_n - 1 = 0 and 0 <= x_i <= 1 for each i, in order; n < p.
        xs = e.fact.xs
        assert len(facts) == 1 + len(xs) < p and isinstance(facts[0], EqZero), f"OneHotSum {i}: {facts}"
        assert _expand(s, facts[0].e) == {**{((x, 1),): 1 for x in xs}, (): p - 1}, f"OneHotSum {i}: {facts[0]}"
        assert all(f == Range(var(x), 0, 1) for x, f in zip(xs, facts[1:], strict=True)), f"OneHotSum {i}"
    elif e.rule in ("IntervalGroup", "IntBoundGroup"):
        # e = r + sum w_m * m over the group's members m (none in r), w in the onehot fact's order.
        if e.rule == "IntervalGroup":
            r, onehot = facts
            whole = e.fact.e
        else:
            zero, r, onehot = facts
            whole = zero.e
            assert (zero.L, zero.H) == (0, 0), f"IntBoundGroup {i}: {zero} is not N(e) = 0"
        w = e.data["w"]
        assert len(w) == len(onehot.xs) and all(-p < 2 * x < p for x in w), f"{e.rule} {i}: {e.data}"
        rest = dict(r.e)
        assert not any(((x, 1),) in rest for x in onehot.xs), f"{e.rule} {i}: {r} holds a member"
        for x, wx in zip(onehot.xs, w, strict=True):
            if wx:
                rest[((x, 1),)] = wx % p
        assert rest == dict(whole), f"{e.rule} {i}: {r} and the weights {w} do not make {whole}"
        if e.rule == "IntervalGroup":
            assert (e.fact.L, e.fact.H) == (r.L + min(w), r.H + max(w)), f"IntervalGroup {i}: {e.fact}"
        else:
            ((x, wx),) = ((x, wx) for x, wx in zip(onehot.xs, w, strict=True) if var(x) == e.fact.e)
            assert e.fact.values == {0} and not r.L <= -wx <= r.H, f"IntBoundGroup {i}: {e.fact}, w {wx}, {r}"
    elif e.rule == "OneHotSelect":
        # onehot(x_1, ..., x_n) and c0 + sum w_m * m = 0 give x_i in {0} when w_i != -c0.
        onehot, eq = facts
        c0, w = e.data["c0"], e.data["w"]
        assert len(w) == len(onehot.xs), f"OneHotSelect {i}: {e.data}"
        poly = {((x, 1),): wx for x, wx in zip(onehot.xs, w, strict=True) if wx}
        if c0:
            poly[()] = c0
        assert _expand(s, eq.e) == poly, f"OneHotSelect {i}: {eq} is not {poly}"
        ((x, wx),) = ((x, wx) for x, wx in zip(onehot.xs, w, strict=True) if var(x) == e.fact.e)
        assert e.fact.values == {0} and wx != -c0 % p, f"OneHotSelect {i}: {e.fact}, w {wx}, c0 {c0}"
    elif e.rule == "OneHotLast":
        # onehot(x_1, ..., x_n) and x_i in {0} for each i != j, in order, give x_j in {1}.
        onehot, zeros = facts[0], facts[1:]
        assert isinstance(onehot, OneHot) and e.fact.values == {1}, f"OneHotLast {i}: {facts}"
        others = [var(x) for x in onehot.xs if var(x) != e.fact.e]
        assert len(others) == len(onehot.xs) - 1, f"OneHotLast {i}: {e.fact} not a member"
        assert [f.e for f in zeros] == others, f"OneHotLast {i}: {zeros}"
        assert all(isinstance(f, InSet) and f.values == {0} for f in zeros), f"OneHotLast {i}: {zeros}"
    elif e.rule in ("ExcludeRoot", "ExcludeLow", "ExcludeHigh"):
        # x - v != 0 and x's set (range) give it without v (v its lo, its hi).
        ne, known = facts
        assert known.e == e.fact.e and len(known.e) == 1, f"{e.rule} {i}: {known} and {e.fact}"
        x = known.e[0][0]
        rest = dict(_expand(s, ne.e))
        assert rest.pop(x, None) == 1 and rest.keys() <= {()}, f"{e.rule} {i}: {ne} is not x - v != 0"
        v = -rest.get((), 0) % p
        if e.rule == "ExcludeRoot":
            assert e.fact.values == known.values - {v}, f"ExcludeRoot {i}: {known} without {v} is not {e.fact}"
        elif e.rule == "ExcludeLow":
            assert v == known.lo and e.fact == Range(known.e, v + 1, known.hi), f"ExcludeLow {i}: {e.fact}"
        else:
            assert v == known.hi and e.fact == Range(known.e, known.lo, v - 1), f"ExcludeHigh {i}: {e.fact}"
    elif e.rule == "OpenGate":
        # g != 0 => lo <= e <= hi and g != 0 give lo <= e <= hi.
        gate, nonzero = facts
        assert _expand(s, gate.g) == _expand(s, nonzero.e), f"OpenGate {i}: {gate} and {nonzero}"
        assert (e.fact.lo, e.fact.hi) == (gate.lo, gate.hi), f"OpenGate {i}: {gate} gives {e.fact}"
        assert _expand(s, e.fact.e) == _expand(s, gate.e), f"OpenGate {i}: {gate} gives {e.fact}"
    elif e.rule == "Split":
        # Gamma, c = 0 |- phi and Gamma, c != 0 |- phi give phi, discharging each premise's assumption.
        zero, nonzero = (log[j] for j in e.data["discharges"])
        assert len(facts) == 2 and facts[0] == facts[1] == e.fact, f"Split {i}: {facts} to {e.fact}"
        assert zero.rule == nonzero.rule == "Assume", f"Split {i}: discharges {zero}, {nonzero}"
        assert isinstance(zero.fact, EqZero) and isinstance(nonzero.fact, NonZero), f"Split {i}"
        assert _expand(s, zero.fact.e) == _expand(s, nonzero.fact.e), f"Split {i}: {zero.fact}, {nonzero.fact}"
        assert not log.scope(i) & set(e.data["discharges"]), f"Split {i}: rests on its assumptions"
    elif e.rule == "Cases":
        # C (e = 0 over V), v in D_v for each v of V, then Gamma, V = a |- phi for each a in
        # cases(V, C), found again: the product of the D_v, each ascending, kept where C holds.
        vs = [x.v for x in e.data["vars"]]
        cases, gone = e.data["cases"], e.data["discharges"]
        n, m = len(vs), len(cases)
        nc = len(facts) - n - m
        assert nc >= 0 and len(gone) == m, f"Cases {i}: {len(facts)} premises, data {e.data}"
        cons, sets, subs = facts[:nc], facts[nc : nc + n], facts[nc + n :]
        assert all(isinstance(f, EqZero) for f in cons), f"Cases {i}: constraints {cons}"
        assert all(isinstance(f, InSet) and f.e == var(v) for v, f in zip(vs, sets, strict=True)), f"Cases {i}"
        polys = [_expand(s, f.e) for f in cons]
        assert all(P.variables_of(c) <= set(vs) for c in polys), f"Cases {i}: a constraint not over {vs}"
        domains = [sorted(f.values) for f in sets]
        found = [list(a) for a in itertools.product(*domains) if all(_at(c, dict(zip(vs, a)), p) == 0 for c in polys)]
        assert cases == found, f"Cases {i}: cases {cases}, not cases(V, C) = {found}"
        assert all(f == e.fact for f in subs), f"Cases {i}: a case proves another fact than {e.fact}"
        every = {j for leaves in gone for j in leaves}
        for a, leaves, j in zip(cases, gone, e.premises[nc + n :], strict=True):
            assert len(leaves) == n, f"Cases {i}: discharges {leaves} for {a}"
            for v, c, leaf in zip(vs, a, leaves, strict=True):
                assert log[leaf].rule == "Assume", f"Cases {i}: discharges {log[leaf]}"
                want = P.add(P.var_poly(v), P.const(c, p), p, -1)
                assert _expand(s, log[leaf].fact.e) == want, f"Cases {i}: {log[leaf].fact} is not v - {c} = 0"
            # A case rests only on its own case's assumptions among these.
            assert not (log.scope(j) & every) - set(leaves), f"Cases {i}: case {a} rests on another's"
        assert not log.scope(i) & every, f"Cases {i}: rests on its assumptions"
    elif e.rule in ("CaseZero", "CaseNonzero"):
        # f := (c = 0 ? a : b) and c = 0 (c != 0) give f := a (b): f - a = 0 for a polynomial a.
        case, guard = facts
        assert _expand(s, guard.e) == _expand(s, case.c), f"{e.rule} {i}: {guard} is not about {case.c}"
        branch = case.a if e.rule == "CaseZero" else case.b
        if isinstance(branch, Case):
            assert e.fact == CaseDef(case.f, branch.c, branch.a, branch.b), f"{e.rule} {i}: {e.fact}"
        else:
            f_minus = P.add(P.var_poly(case.f), dict(branch), p, -1)
            assert isinstance(e.fact, EqZero) and _expand(s, e.fact.e) == f_minus, f"{e.rule} {i}: {e.fact}"
    elif e.rule == "UnitCancel":
        # d != 0 for each inverse, then q' = 0, with (prod d) * q - q' = sum h * (d * inv - 1).
        inverses, cofactors = e.data["inverses"], e.data["cofactors"]
        n = len(inverses)
        assert len(facts) == n + 1 and len(cofactors) == n, f"UnitCancel {i}: {facts}, data {e.data}"
        assert all(isinstance(f, NonZero) for f in facts[:n]) and isinstance(facts[n], EqZero), f"UnitCancel {i}"
        times, units = _expand(s, e.fact.e), {}
        for d, inv, h in zip(facts[:n], inverses, cofactors, strict=True):
            d = _expand(s, d.e)
            assert d == s._inverse_of[inv.v], f"UnitCancel {i}: {inv} is not the inverse of {d}"
            times = P.mul(times, d, p, _CHECK_LIMIT)
            unit = P.add(P.mul(d, P.var_poly(inv.v), p, _CHECK_LIMIT), P.const(1, p), p, -1)
            units = P.add(units, P.mul(dict(h.e), unit, p, _CHECK_LIMIT), p)
        left = P.add(times, _expand(s, facts[n].e), p, -1)
        assert left == units, f"UnitCancel {i}: (prod d) * q - q' is not the cofactors' sum"
    elif e.rule == "EmptySet":
        assert not facts[0].values, f"EmptySet {i}: {facts[0]} is not e in the empty set"
    elif e.rule == "EmptyRange":
        assert facts[0].hi < facts[0].lo, f"EmptyRange {i}: {facts[0]} is not empty"
    elif e.rule == "Conflict":
        # e != 0 and e = 0 give bottom.
        nonzero, zero = facts
        assert _expand(s, nonzero.e) == _expand(s, zero.e), f"Conflict {i}: {nonzero} and {zero}"
    elif e.rule == "Define":
        # Gamma, r - e = 0 |- phi gives Gamma |- phi: r not in e, nor in phi, nor in
        # another leaf the premise rests on.
        (phi,) = facts
        (leaf,) = e.data["discharges"]
        r = e.data["r"].v
        assert phi == e.fact and log[leaf].rule == "Name", f"Define {i}: {facts}, discharges {log[leaf]}"
        named = _expand(s, log[leaf].fact.e)
        assert named.pop(((r, 1),), None) == 1 and r not in P.variables_of(named), f"Define {i}: {log[leaf].fact}"
        assert r not in _fact_vars(s, e.fact), f"Define {i}: {e.fact} mentions r"
        others = log.leaves(e.premises[0]) - {leaf}
        assert not any(r in _fact_vars(s, log[j].fact) for j in others), f"Define {i}: another leaf mentions r"
        assert leaf not in log.leaves(i), f"Define {i}: rests on its Name leaf"
    elif e.rule == "AnyOf":
        # Every fact of the option i gives AnyOf(G_1, ..., G_k).
        k = e.data["i"]
        assert 0 <= k < len(e.fact.options) and list(e.fact.options[k]) == facts, f"AnyOf {i}: {facts}, {e.fact}"


def check_names(solvers) -> None:
    """Each internal name stands for one expression among a solver and its forks.

    A name's premise r - e is a Name leaf (a fork's is its parent's), and
    every Name leaf for r in one tree of forks, whose logs read their
    parents' entries, has the same e once expanded.
    """
    held: dict = {}
    for s in solvers:
        root = s.log
        while root.parent is not None:
            root = root.parent
        for r, i in s._name_premise.items():
            prem, name = s._premises[i], s.table.name(r)
            leaf = s.log[prem.entry]
            assert leaf.rule == "Name" and prem.expr[0] == name, f"name {name}: premise {prem.expr}"
            e = P.add(P.var_poly(r), _expand(s, leaf.fact.e), s.p, -1)
            assert r not in P.variables_of(e), f"name {name}: {leaf.fact} is not {name} - e = 0"
            e = P.freeze(e)
            assert held.setdefault((id(root), r), e) == e, f"name {name} stands for two expressions"


def check_rewrite(s, i: int) -> None:
    """Entry i is one Rewrite: from x - t = 0 and phi, a phi' with phi[x := t] = phi'[x := t]."""
    log = s.log
    e = log[i]
    assert len(e.premises) == 2, f"Rewrite {i}: {len(e.premises)} premises"
    eq, phi = (log[j].fact for j in e.premises)
    assert isinstance(eq, EqZero), f"Rewrite {i}: its first premise is {eq}"
    assert isinstance(e.data.get("x"), Variable), f"Rewrite {i}: data {e.data}"
    x = e.data["x"].v
    t = P.add(P.var_poly(x), _expand(s, eq.e), s.p, -1)
    assert x not in P.variables_of(t), f"Rewrite {i}: {eq} is not x - t with x's coefficient 1"

    def at_t(term) -> P.Poly:
        return P.substitute(_expand(s, term), lambda v: t if v == x else None, s.p, _CHECK_LIMIT)

    before, after = _shape(phi), _shape(e.fact)
    assert before[0] == after[0], f"Rewrite {i}: {phi} and {e.fact} differ in more than polynomials"
    for a, b in zip(before[1], after[1], strict=True):
        assert at_t(a) == at_t(b), f"Rewrite {i}: {phi} and {e.fact} differ with x := t"


def _at(a: P.Poly, values: dict, p: int) -> int:
    """a's value where each variable has its value in ``values``."""
    total = 0
    for m, c in a.items():
        for v, k in m:
            c = c * pow(values[v], k, p) % p
        total += c
    return total % p


def _same(s, a, b) -> bool:
    """Two of a fact's polynomials are equal, as given or once expanded."""
    return a == b or _expand(s, a) == _expand(s, b)


def _variable(s, term):
    """The variable that ``term`` is, once expanded; None if it is not one."""
    a = _expand(s, term)
    if len(a) == 1:
        ((m, c),) = a.items()
        if c == 1 and len(m) == 1 and m[0][1] == 1:
            return m[0][0]
    return None


def _expand(s, term) -> P.Poly:
    """A fact's polynomial, expanded: as written, a name is its variable, an inverse's too."""
    if isinstance(term, Written):
        names = s.table._ids  # the caller's names, and the solver's own
        return P.expand(term.expr, lambda n: P.var_poly(names[n]), s.p, _CHECK_LIMIT)
    return dict(term)


def _shape(fact) -> tuple[tuple, list]:
    """A fact a Rewrite may read: what is not a polynomial, and its polynomials."""
    if isinstance(fact, (EqZero, NonZero)):
        return (type(fact),), [fact.e]
    if isinstance(fact, Range):
        return (Range, fact.lo, fact.hi), [fact.e]
    if isinstance(fact, InSet):
        return (InSet, fact.values), [fact.e]
    if isinstance(fact, Gated):
        return (Gated, fact.lo, fact.hi), [fact.g, fact.e]
    raise AssertionError(f"Rewrite reads {fact}")


def goal_fact(g):
    """The fact an answer to the goal g (Zero, Bounded or AnyOf) proves, as the caller writes it."""
    if isinstance(g, Zero):
        return EqZero(Written.of(g.e))
    if isinstance(g, Bounded):
        return Range(Written.of(g.e), 0, g.hi)
    assert isinstance(g, AnyOfGoal), g
    return AnyOf(tuple(tuple(goal_fact(x) for x in goals) for _, goals in g.options))


def goals_fact(goals):
    """The fact an answer of entails to ``goals`` proves: the one goal's, else AnyOf with one option."""
    goals = list(goals)
    if len(goals) == 1:
        return goal_fact(goals[0])
    return AnyOf((tuple(goal_fact(g) for g in goals),))


def check_answer(s, goal, verdict) -> None:
    """An answer: its proof, if it has one, ends in ``goal``, the fact asked, and rests on Input and Def leaves only.

    Every internal name's Name leaf is discharged (Define) and every
    Assume leaf (Split, Cases). In a fork, its own assumptions may be left,
    and the names they mention (Define cannot discharge those).
    """
    proof = s.proof_of(verdict)
    if proof is None:
        return
    log = s.log
    assert log[proof].fact == goal, f"answer to {goal} proves {log[proof].fact}"
    left = log.leaves(proof)
    kinds = {log[j].rule for j in left}
    if s._i_depth == 0:
        assert kinds <= {"Input", "Def"}, f"answer to {goal} rests on {sorted(kinds)}"
        assumed = [j for j in log.scope(proof) if log[j].rule == "Assume"]
        assert not assumed, f"answer to {goal} rests on assumptions {assumed}"
        return
    assert kinds <= {"Input", "Def", "Assume", "Name"}, f"answer to {goal} in a fork rests on {sorted(kinds)}"
    for j in left:
        if log[j].rule == "Name":
            r = s._name_leaves[j]
            elsewhere = [k for k in left if k != j and r in _fact_vars(s, log[k].fact)]
            assert elsewhere or r in _fact_vars(s, goal), f"answer to {goal}: name {s.table.name(r)} not discharged"


def _fact_vars(s, fact) -> set:
    """The variables a fact mentions, its polynomials expanded (a Case's branches, an AnyOf's options too)."""
    if isinstance(fact, (EqZero, NonZero, Range, InSet, IntRange)):
        return set(P.variables_of(_expand(s, fact.e)) if isinstance(fact.e, Written) else P.variables_of(dict(fact.e)))
    if isinstance(fact, Gated):
        return _fact_vars(s, Range(fact.g, 0, 0)) | _fact_vars(s, Range(fact.e, 0, 0))
    if isinstance(fact, OneHot):
        return set(fact.xs)
    if isinstance(fact, AnyOf):
        return set().union(*(_fact_vars(s, g) for o in fact.options for g in o))
    if isinstance(fact, (Case, CaseDef)):
        out = {v for t in (fact.c, fact.a, fact.b) for v in _branch_vars(s, t)}
        return out | {fact.f} if isinstance(fact, CaseDef) else out
    return set()


def _branch_vars(s, b) -> set:
    """The variables of a Case's branch: a polynomial or a Case."""
    if isinstance(b, Case):
        return _fact_vars(s, b)
    return set(P.variables_of(dict(b)))
