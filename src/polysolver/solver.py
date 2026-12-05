"""PolySolver: decides  P and R and Defs |= (q = 0)  over F_p. Sound, incomplete.

The answer to a query q is ``Implied`` (with what it rests on) or
``Unknown``; there is no "not implied". The solver knows nothing about
circuits: only variables, polynomials, ranges and definitions.

Goals: ``Zero(e)`` is e = 0, decided by the rules below (``implies``);
``Bounded(e, hi)`` is 0 <= e <= hi on e's representative, decided by the
interval of e over the domains (``bounded``); ``AnyOf(options)`` holds if
the goals of some option all hold, the options tried in order. ``entails``
decides a conjunction of goals and returns one verdict resting on all of
them. A goal that mentions a conditional definition (a quotient is one) is
first split by rule I, and then decided in each case.

The store:
- P: premises, polynomials each read as "= 0" (add_premise). Trusted.
  A fresh name's definition (add_range_of, rule RT) is a premise too,
  with the tags of the facts it rests on.
- R: ranges lo <= x <= hi on the integer representative of x (add_range).
  Trusted. A range on an expression e (add_range_of) is kept as a fresh
  variable r with the premise r - e and the range on r: r is a name for e,
  so every model extends by r := e.
- G: gated ranges, g != 0 => lo <= e <= hi (add_gated_range). Trusted.
  One stays closed until rule GR opens it: then its range is kept as
  add_range_of keeps one.
- Dom: per variable, lo <= x <= hi and optionally a finite set of values,
  with tags naming the premises, ranges and solved equations it rests on.
- Sol: solved equations x = t, from a checked equation (add_solved) or
  from a domain with one value (a pin). t never mentions a solved variable, and x
  is replaced by t in the premises (as the rules read them) and in queries.
- NZ index (the nonzero index): polynomials known to be nonzero, with
  tags. Rule NZ' puts in the factors it shows nonzero by their interval;
  a fork also holds its != 0 assumptions.
- Defs: definitions of fresh variables, passed with a query. No premise
  mentions them, so they need no check.

Invariant I: every assignment over F_p that satisfies P, R and G (a model)
satisfies every fact in Dom and Sol, every derived premise, and every entry
of the nonzero index. Hence every premise, as rewritten under Sol, holds in
every model, and so does every Implied verdict. Each rule below
keeps I using only facts already in the store, so the rules may fire in any
order and at any time: scheduling changes what is found and what it costs,
never soundness.

Rules that add to the store, each a local implication:
- D (domain): a premise that mentions only x, each of whose top-level
  factors is a nonzero constant or a*x + b, gives x in {-b/a}: F_p has no
  zero divisors. So x - c pins x, and x(x - 1) gives {0, 1}.
  In a fork (below), a premise over several variables is read the same way
  once its factors known to be nonzero are dropped: a nonzero constant, a
  factor in the nonzero index, or one whose interval excludes 0. So x * y
  with y != 0 gives x = 0. Outside forks this is not tried (a cost policy);
  rule NZ' below does it everywhere, with a wider test of "nonzero".
- O (one-hot), on a premise whose variables are all in [0, 1]:
  - group part: the premise reads x_1 + ... + x_n - c with c in {0, 1}.
    The integer sum is in [0, n] and n < p (the constructor requires
    max_terms < p), so it is c: with c = 0 every x_i is 0, a single x_1 is
    c, and otherwise exactly one x_i is 1 (the premise is a group).
  - selector part: a premise w_0 + sum w_x * x over members of a group
    reads w_0 + w_j for the member j that is 1. Every member whose weight
    (0 if absent) is not -w_0 is 0; if one member is left, it is 1.
- C (case split): premises Q over variables that each have a finite set of
  values. Every model, restricted to the variables of Q, is a solution of Q
  over those sets, so x = v holds if every solution has x = v
  (enumeration.fixed_values). Leaving premises out of Q loses completeness
  only.
- H (case hull): a variable y with no range, and premises that tie it to
  variables with finite sets (others ranged). Every model, restricted to
  those variables' group (rule C's), is one of its cases. In each case,
  with the case's values put in, such a premise may be linear, with y its
  only unranged variable: IB's open end reads it as a range for y. If
  every case gives one, y lies in their hull [min lo, max hi]. A case with
  none, no case, or a search over the caps: nothing. Only with IB on.
  Example: the fresh name r of (ptr - shift(f)) / 4, r in [0, 16383], with
  the flags f in four cases of shift 0..3: ptr in [s, s + 65532] in each,
  so ptr in [0, 65535].
- S' (no-wrap pins): rule S below with G = 1, for the terms a domain can
  hold. A premise over ranged variables that reads as a sum of non-negative
  terms whose integer value cannot reach p gives a_i = 0 for each linear
  term, and x = -t/w for each square (w*x + t)^2 over one variable.
- IB (integer bounds): a linear premise over ranged variables that
  cannot wrap around p is an equation between integers, and each of its
  terms is then bounded by the others. Example: c0 + 256*c1 + 65536*c2 =
  16776736 with c0, c1 bytes and c2 in {0, 255}. The left side is at most
  16777215 < p, so the equation holds over the integers, and its digits
  follow: c2 = 255, then c1 = 254, then c0 = 32. In general: read each
  coefficient as a small signed integer; over the ranges the sum lies in
  some [lo, hi]; if -p < lo and hi < p, the only multiple of p in there is
  0, so the integer sum is 0. A one-hot group's members count as one term
  whose value is the weight of the member that is on, so a member whose
  weight cannot fit is 0.
  Its open end: a linear premise whose variables are all ranged but one,
  y, reads y = k * (the rest) with k = -1/c_y. The rest, read the same
  way, lies in some integer [lo, hi]; if that crosses no multiple of p
  (lo // p = hi // p = j), y lies in [lo - j*p, hi - j*p]. Example: the
  fresh name r of v - 1 in [0, 255] (add_range_of) gives v in [1, 256].
  A policy: only premises that mention a fresh name (add_range_of's, RT's)
  are read this way, unless OPEN_END_EVERYWHERE.
- NZ' (nonzero factors, the store side of rule NZ below): a premise
  F_1 * ... * F_n, read under Sol, with some factor known nonzero: a factor
  in the nonzero index, or an affine factor whose integer interval over the
  ranges holds no multiple of p (its value as an integer is congruent to
  it, and is never a multiple of p). F_p has no zero divisors, so the
  product F of the other factors is 0. A factor shown nonzero by its
  interval goes into the nonzero index. If F is in one variable x, x's
  domain narrows to the roots of its factors, as in rule D. If x occurs in
  F only as c * x (a pivot), the equation x = -(F - c*x)/c is proposed and
  checked like any equation (rule NZ proves it), but only in add_solved_all,
  after the caller's equations (_run_queue). Otherwise nothing is
  stored: rule NZ answers queries about F from the premise itself. No
  premise is derived. Example: (a - f) * (f + 256 - a) with a and f in
  [0, 255]: f + 256 - a lies in [1, 511], so it goes into the index, and
  a = f is proposed. The interval must hold no multiple of p, not merely
  span less than p: [1, p] holds p.
- RT (range transfer): when a checked equation x = t replaces x, x's
  domain would go unread (no premise mentions x any more), so it carries
  over to t. For t = y + b (or b - y), y's domain narrows to x's shifted
  (mirrored): a finite set value by value, a range if the moved range does
  not wrap around p. Any other affine t gets a fresh variable r with the
  premise r - t and x's domain, as add_range_of does (r is a name for t).
  Example: x a byte and x = y make y a byte.
- GR (open a gated range): a closed gated range g != 0 => lo <= e <= hi
  whose gate is known nonzero: g reads as a nonzero constant under Sol, or
  rule N, S or NZ proves g - 1 = 0 (a policy: a 0/1 gate, as a lookup's
  multiplicity is). Then every model has lo <= e <= hi, which is stored as
  add_range_of stores a range: e's domain if e is a bare variable, else a
  fresh name r with the premise r - e and the range on r. Example: the
  gated range m != 0 => v - 1 in [0, 255], with m - 1 = 0 proved, gives v
  in [1, 256] (IB's open end).
- Collapse: a domain with one value v gives x = v, which goes into Sol.
- Checked equation: the work list checks every proposed x = t through
  _check_equation. It goes into Sol once rule N, S or NZ proves x - t.
A contradiction (an empty domain, no group member left that can be 1, C
with no solution, a premise all of whose factors are nonzero) means P and
R have no model, so anything follows. The
policy is to use nothing (C's are counted).

Rules that answer a query, q rewritten under Sol and Defs, cheapest first:
- N (normalize): q has the same zero key as a premise, so they differ by a
  nonzero factor.
- S (no-wrap split): a premise G * (sum c_i*a_i + sum c_j*L_j^2), each L_j
  an affine form w.x + t, over ranged variables. With every c as its
  representative in [1, p) and every w and t as a signed integer, each term
  is a non-negative integer. If their sum cannot reach p (_no_wrap_terms),
  then where G != 0 the sum is 0, so every term is: the premise implies
  G * a_i = 0 and G * L_j = 0.
- NZ (nonzero factor): a premise F_1 * ... * F_n, read under Sol, whose
  factors other than those known nonzero (as in NZ') multiply to c * q for a
  constant c != 0. F_p has no zero divisors, so q = 0. It is rule NZ''s
  check, as rule S is the query side of S'.
- L (sum), the reverse of S, with no side condition: q is written
  G * (t_1 + ... + t_n), and N, S or NZ proves G * t_j for every j. Then q,
  their sum, is 0.
- I (conditional split): the goal mentions f := Cond(g, z, nz), which is z
  if g = 0 and nz otherwise. Each guard g is read in the solver at hand:
  if the cheap check (N, S, NZ) proves g = 0, f is z; if g is a nonzero
  constant or in the nonzero index, f is nz. If some guard is neither,
  every model has g = 0 or g != 0, so the goal is asked again in two
  forks, one with the premise g = 0 and one with g in the nonzero index;
  Implied in both gives the goal. A guard shared by several definitions
  is split on once, since the fork decides it for all of them. The goal
  is split as a whole: an AnyOf is decided per case, so its options may
  hold in different cases. At most COND_CAP forks deep. If some e in the
  nonzero index has e = 0 implied, the fork has no model, and the goal
  holds there ("trivial").
  A Quotient(n, d), which is n / d if d != 0 and 0 otherwise, is the Cond
  (d, 0, n * inv(d)) (make_defs), so rule I splits on its denominator.
- U (unit cancel): q, rewritten under Sol and Defs, mentions an inverse
  atom inv(d) (poly.py). It enters only through a quotient's branch
  n * inv(d), which rule I picks where d is known nonzero.
  clear_denominators, given the nonzero index, clears it by multiplying q
  by d (only for a d in the index; without it nothing is cleared): if
  q = q1 * inv(d) + q0, the key is that of d * q = q1 + q0 * d. Implied
  gives d * q = 0, and q = 0 as d != 0 and F_p has no zero divisors. An
  inverse atom may occur only to the first power, and one left uncleared
  is a decline.
- QC (case split at query time), when N, S and L leave q open (a q with
  no conditional or inverse atom): q mentions variables with finite sets.
  Their group (rule C's: the premises tying them to other variables with
  finite sets, here also the premises over one of them) has cases, the
  solutions of those premises over the sets, and every model is one of
  them. q holds if in every case, with the case's values put in, it is 0,
  or what is left is proved by N, S or NZ (true in every model, so in the
  case's). The search is rule C's (enumeration.find_case): it looks for a
  case where q does not hold and stops at the first. Rule C pins the values
  every case shares; QC answers one query, so it can use cases that
  disagree. Nothing is added to the store.
  Its fork tier, for a case the cheap check misses: a fork that fixes only
  q's own finite-set variables (the seeds) to the case's values. The case
  holds if the fork has no model, or N, S or NZ prove q there, once its
  propagation (D, O, S', IB, NZ', GR) has run: every model in the case is
  a model of the fork. One fork serves every case with the same seed
  values; at most QC_FORK_CAP forks per query, COND_CAP deep. The fork is
  asked only the cheap check, so it makes no fork of its own.

The fork for an assumption a = 0 or a != 0 (_assuming) is a child solver
holding a slice of this one's store (premises near the query, the solved
equations they mention, the domains of their variables, the closed gated
ranges over those variables, the nonzero index) plus the assumption: the premise a, or a in the nonzero index. Every copied
fact holds in every model of P and R (I), so every model of P and R with
the assumption is a model of the fork's inputs, and a fork verdict holds
there. In a fork, I reads: every model of P, R and the fork's assumptions.
So an entry a * x + b of the nonzero index whose root -b/a is an end of
x's domain removes that end (repeated until nothing changes): x != 0 with
x in [0, 255] gives [1, 255].
Any slice is sound; a smaller one loses completeness only. Fork verdicts
serve one query and never enter this solver's caches.

The contract that keeps each rule local:
- D, O, C, H, S' and IB change the store only through _narrow_domain, with
  tags naming every premise and domain they read (_premise_tags,
  _domain_tags). NZ' changes it through _narrow_domain, through entries of
  the nonzero index, each with the tags of what it read, and by proposing
  equations, which enter Sol through _check_solved. RT changes it only
  through _narrow_domain and, for a fresh name, its definition premise,
  tagged with x's domain and the solved equation. GR changes it the same
  way, tagged with the gated range and the gate's proof.
  O's group index only says where its selector part should look, and that
  part re-reads the group.
- Every record of the store points at the entry of the log (proof.py)
  whose fact it is, and the methods that write records take that entry:
  _add_premise, _narrow_domain, _substitute, and the non-zero index, the
  groups and the gated ranges. The caller's facts are Input leaves, a
  fresh name's premise a Name leaf, a fork's assumption an Assume leaf.
  A variable's range and its finite set are two records, each with its
  entry; with a set, the range is the set's Hull. A narrowed range is the
  Meet of the old one and the new fact; a narrowed set is MeetSet, Filter
  by the range, and Hull. A pin is Pin from the set {v} (Enumerate first
  if there is only the range [v, v]), and a back-substituted value is
  Rewrite by the new equation. An entry of the nonzero index that NZ'
  puts in is Interval and NonzeroInterval. A group's record is
  OneHotSum over the members its premise has now, made again when they
  change. C's pin and H's range rest on Cases over their group's cases,
  each case argued from its Assume leaves v - a(v) = 0, which the Cases
  discharges. A rule that does not record its own step yet gets a Hole,
  named after it and resting on its tags.
- The rules that answer a query give, with an Implied, the proof of its
  zero key = 0: rule N at once, rules S, NZ and L pending (_LazyProof),
  made from what they read only when the proof is asked for (proof_of,
  certificate) or stored (an accepted equation's entry). An answer of
  implies is the proof of q = 0 as asked, pending too: rule U's rests on
  UnitCancel, rule I's on CaseZero and CaseNonzero from the Case's Def
  leaf (the definitions rule I resolved carry those proofs, _Resolved), on
  Split over its two forks, or, in a fork with no model, on Conflict and
  ExFalso. Rule QC's (pending) is Cases over its group's cases. A fork's
  entries stay in its own log; Split and Cases make those their proof
  reaches entries of the parent's (Log.adopt), and discharge the fork's
  Assume leaves. Rule QC's verdict is cached, so it keeps no fork: once
  q holds, each fork's proof is made and only the entries it reaches are
  kept (Log.kept); rule I's verdict, never cached, holds its two forks
  until its proof is made or the verdict is dropped. An answer of
  bounded is Interval, Reduce, the Rewrites
  back to e and Weaken to [0, hi]; one of an AnyOf (and of entails on
  several goals, AnyOf with one option) is AnyOf from the proofs of the
  option's goals. proof_of then discharges, by Define, each internal
  name whose Name leaf the answer rests on, so its leaves are the
  caller's facts and the query's definitions; a goal never mentions an
  internal name (implies, bounded and make_defs refuse one).
- _substitute is called only for pins (_substitute_pins) and for
  checked equations (_check_solved); for the latter it
  runs RT. An equation between several variables (a_i = b_i from a sum of
  squares, x = t from NZ') is therefore never a rule's conclusion: it is
  proposed, and rules N, S and NZ check it like any other.

Triggers, which are scheduling only:
- add_premise: D on a premise that mentions one variable as written.
- The work list (_run_queue), run by propagate() and add_solved_all. It
  holds premises and equations, and empties the premises before each
  equation check. Its docstring states the order in one place:
  - premises: D, O, S', IB and NZ' on every premise whose reading changed:
    added (also while the list runs), rewritten by a substitution, or
    with a variable newly ranged, newly in [0, 1] or in a new group; with
    IB or NZ on, also with a variable whose domain narrowed in any way.
  - gated ranges, once no premise is left: GR tests each closed one that
    is new, or that a premise read since its last test mentions (through
    a variable of its gate); one that opens puts its premise and range on
    the list, which are read before any equation.
  - equations: the caller's and rule NZ''s proposals (add_solved_all
    only), checked the same way (_check_equation, _check_solved) by N, S
    and NZ, lowest index first; the caller's have the lowest indices, in
    the caller's order. A caller's equation that is Unknown, with x
    unsolved and a set of case_split_trigger values (a policy: the
    caller's, 3 by default), starts C on x's group; if that pins
    anything, the equation is checked again after the pins (without C).
    Then rule H on each variable of the equation with no range (once per
    variable and set of solved equations); if it ranges one, the equation
    is checked again after the work list reads the new range.
    A rejected caller equation waits on its variables and the premises
    that mention them; a substitution or a narrowed domain there puts it
    back on the list. A rejected NZ' proposal starts no C and does not
    wait: it leaves the batch, and its premise proposes again, read
    afresh, when it is read again.
  - NZ''s own equations: in add_solved_all only, once no premise or
    submitted equation is ready, one at a time (_nz_proposals): its
    candidates read again in premise id order, a lossless replacement
    first (one that keeps x's range readable, _nz_pivot), a lossy one only
    if none is accepted. So the caller's equations have the first choice
    of which variable to replace, and the choice does not depend on the
    order premises were read in (which follows variable ids).
    add_solved_all([]) is the call with no caller equations; propagate()
    and a fork that only propagates propose nothing.

Termination: domains only shrink and a variable is substituted at most
once, so there are finitely many changes. Forks (rules I and QC) nest at
most COND_CAP deep, and QC makes at most QC_FORK_CAP per query. Each one puts a waiting
equation back at most once, and an accepted one is done, so the work list
runs empty. C runs at most once per check, within CASE_SPLIT_GROUP_CAP
cases and CASE_SPLIT_NODE_CAP values tried; so does H, which ranges a
variable that had no range, and tries one at most once per set of solved
equations. IB may narrow a range by
only 1 at a time, back and forth along a chain of premises, so it
narrows from one premise at most INTEGER_BOUNDS_CAP times. RT runs once
per substitution. NZ' stores narrowings and entries of the nonzero index
(once per zero key). Proposing an equation takes its premise out of
_nz_pending, and only a re-reading, which takes one of the finitely many
changes, puts it back; a scan proposes each candidate at most once, so a
scan with no accepted proposal ends the work list. GR opens each gated
range at most once, and tests one again only after a premise was read.
"""

from __future__ import annotations

import heapq
import itertools
import sys
import time
from collections import defaultdict, deque
from collections.abc import Callable, Iterable, Iterator, Mapping
from dataclasses import dataclass, field, replace
from typing import ClassVar, NamedTuple

from . import poly as P
from .certificate import encode as encode_certificate
from .defs import NO_DEFS, Cond, Defs, Expanded, InvalidDefs, Opaque, Quotient
from .enumeration import (
    AllPass,
    Found,
    GaveUp,
    NoSolution,
    Solutions,
    all_cases,
    find_case,
    fixed_values,
)
from .expr import Expr, product_factors, sum_terms, variables
from .proof import AnyOf as AnyOfFact
from .proof import (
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
    Term,
    Variable,
    Written,
)
from .table import Var, VarTable

BABYBEAR = 2013265921
# Rule C gives up on a group with more cases than this, or a search that tries
# more values. keccak's largest group has 243 cases (five variables).
CASE_SPLIT_GROUP_CAP = 4096
CASE_SPLIT_NODE_CAP = 100_000
# Rule I's fork takes the premises within this many hops of the goal's
# variables, and declines over the cap. Any slice is sound.
FORK_HOPS = 1
FORK_PREMISE_CAP = 200
# Rule I splits on each open guard (a quotient's denominator is one): at
# most this many forks deep. Rule QC's forks count too.
COND_CAP = 6
# Rule QC's fork tier makes at most this many forks for one query.
QC_FORK_CAP = 4
# Rule IB narrows domains from one premise at most this many times. Each
# narrowing queues the premises over that variable again, so a chain of
# premises can pass narrowings back and forth.
INTEGER_BOUNDS_CAP = 64
# IB's open end reads only premises that mention a fresh name (a policy):
# everywhere, it ranges every variable an equality ties to a ranged one, which
# cost the keccak solver pass 16% and decided nothing more.
OPEN_END_EVERYWHERE = False


# Var -> the variable as a frozen polynomial (_var_term); the same for every table.
_VAR_TERMS: dict[Var, tuple] = {}
# The finite sets {0} and {1}: a variable known to be 0, or 1.
_SET_0 = frozenset((0,))
_SET_1 = frozenset((1,))
# The rules of an Implied that the full check gives and the cheap check does not: L and QC.
_FULL_CHECK_RULES = frozenset({"sum", "qc-split"})


def _signed(c: int, p: int) -> int:
    """The integer in (-p/2, p/2) congruent to the field value ``c``."""
    return c - p if c > p // 2 else c


def _replace_name(e: Expr, name: str, by: Expr) -> Expr:
    """``e`` with each occurrence of the variable ``name`` replaced by ``by``.

    The parts of e without ``name`` are shared, not copied; e itself comes
    back if it has none.
    """
    if isinstance(e, str):
        return by if e == name else e
    if isinstance(e, list):
        if len(e) == 2:  # ["-", a]
            a = _replace_name(e[1], name, by)
            return e if a is e[1] else ["-", a]
        a, b = _replace_name(e[0], name, by), _replace_name(e[2], name, by)
        return e if a is e[0] and b is e[2] else [a, e[1], b]
    return e


class UndefinedVariable(LookupError):
    """A variable is neither declared nor defined, or a goal mentions an internal name: a caller error."""


@dataclass(frozen=True)
class Implied:
    # "trivial" | "normalize" | "nowrap-split" | "sum" | "unit-cancel" | "cond-split"
    # for a Zero goal; "interval" for a Bounded one; "conjunction"
    # for several
    rule: str
    premises: tuple[str, ...] = ()  # tags of the premises used
    ranges: tuple[str, ...] = ()  # variables whose ranges were used
    defs: tuple[str, ...] = ()  # defined variables that occur in q
    # Tags of the solved equations that rewrote q or the premises used. Each
    # was itself checked when it was added (and may rest on earlier ones); a
    # pin (a collapsed range) contributes the tags of the premises behind it.
    solved: tuple[str, ...] = ()
    # For an AnyOf: the labels of the options that held (one per case of a
    # split; each label once, in the order first found).
    chosen: tuple[str, ...] = ()
    # The id of the log entry (proof.Log) whose fact is the goal, or a
    # pending proof that PolySolver.proof_of makes (an answer of implies;
    # the verdicts of rules S, NZ, L, U and I); None until the rules behind
    # this verdict record their steps. A fork's verdict that it has no
    # model (_nonzero_contradicted) carries the proof of bottom.
    proof: object = field(default=None, compare=False)


@dataclass(frozen=True)
class Unknown:
    note: str  # why each rule declined, for triage
    # Machine-readable reason: "opaque", "expansion-limit", "nonzero-constant",
    # "no-match", a near miss of rule S: "nowrap-missing-range", "nowrap-bound",
    # "cond": rule I split and one of its cases was not proved; "quotient":
    # rule U, outside a split, left an inverse atom or did not prove the rest.
    # For a Bounded goal: "no-interval" (not affine over ranged variables) or
    # "interval-bound" (an interval, but wider than the bound).
    kind: str = "no-match"


Verdict = Implied | Unknown


@dataclass(frozen=True)
class Zero:
    """Goal: e = 0 (in F_p)."""

    e: Expr


@dataclass(frozen=True)
class Bounded:
    """Goal: 0 <= e <= hi, for e's representative in [0, p)."""

    e: Expr
    hi: int


@dataclass(frozen=True)
class AnyOf:
    """Goal: the goals of some option all hold. Options are (label, goals), tried in order.

    The label is the caller's name for the option, reported back in
    ``Implied.chosen``.
    """

    options: tuple[tuple[str, tuple[Goal, ...]], ...]


Goal = Zero | Bounded | AnyOf


def _goal_names(g: Goal) -> set[str]:
    """The variable names a goal mentions."""
    if isinstance(g, AnyOf):
        return set().union(*(_goal_names(x) for _, goals in g.options for x in goals))
    return variables(g.e)


def _goal_fact(g: Goal) -> Fact:
    """The fact a goal's proof concludes, its expressions as the caller writes them.

    e = 0 for Zero, 0 <= e <= hi for Bounded, and for AnyOf the AnyOf of
    its options' facts (the labels are the caller's, not part of it).
    """
    if isinstance(g, Zero):
        return EqZero(Written.of(g.e))
    if isinstance(g, Bounded):
        return Range(Written.of(g.e), 0, g.hi)
    if isinstance(g, AnyOf):
        return AnyOfFact(tuple(tuple(_goal_fact(x) for x in goals) for _, goals in g.options))
    raise TypeError(f"not a goal: {g!r}")


def _internal(name: str) -> str:
    """The error for a goal that mentions the internal name ``name``."""
    return f"{name} is an internal name of the solver: a goal mentions only the caller's variables and definitions"


def _rhs_names(rhs) -> set[str]:
    """The variable names a written right-hand side mentions, through every branch."""
    if isinstance(rhs, Cond):
        return variables(rhs.g) | _rhs_names(rhs.z) | _rhs_names(rhs.nz)
    if isinstance(rhs, Quotient):
        return variables(rhs.n) | variables(rhs.d)
    if isinstance(rhs, (Opaque, Expanded)):
        return set()
    return variables(rhs)


class _GuardZero(NamedTuple):
    """A guard g with g = 0 implied: f := Cond(g, z, nz) is z."""

    verdict: Implied


class _GuardNonzero(NamedTuple):
    """A guard g known nonzero: f := Cond(g, z, nz) is nz.

    ``tags``: what g's entry in the nonzero index rests on; () for a
    nonzero constant.
    """

    tags: tuple[str, ...]
    read: _NonzeroRead | None  # g's entry of the nonzero index, read; None for a constant
    values: tuple  # the solved values the entry was read under, as _read_under takes them


@dataclass(frozen=True)
class _Resolved(Defs):
    """Definitions in which rule I resolved Case definitions to one of their branches.

    They are ``source``'s, except that each f in ``derived`` is defined by
    the branch its guard picked. ``derived`` maps f to its proof of f's new
    definition (pending, _LazyProof): CaseZero or CaseNonzero from f's
    definition in ``source``.
    """

    source: Defs = NO_DEFS
    derived: dict = field(default_factory=dict)


class _Domain(NamedTuple):
    """What is known of a variable x: its range lo <= x <= hi, and its finite set if it has one."""

    lo: int
    hi: int
    values: frozenset[int] | None  # x's finite set; lo and hi are then its min and max
    tags: list[str]  # the premises and ranges it rests on
    range_entry: int  # the log entry for lo <= x <= hi
    set_entry: int | None  # the log entry for x in values; None when x has no set


class _SumTerm(NamedTuple):
    """One term of rule IB's integer sum, and the interval its integer value lies in.

    A variable term w * x has ``weights`` {x: w} and ``onehot`` None; its
    value lies between w * x.lo and w * x.hi. A group term is the part
    sum w_m * m of the sum over the members of a one-hot group (a member
    not in the sum has weight 0). Exactly one member is 1, so its value
    is that member's weight, and it lies between the least and the
    greatest weight.
    """

    weights: dict[Var, int]  # signed integers
    onehot: int | None  # a group term: the log entry for onehot(its members)
    lo: int
    hi: int


class _IntegerSum(NamedTuple):
    """A premise read by rule IB as an integer: const + the terms' values.

    The sum is the integer value of k * e, for the premise's key e; its
    terms' intervals read the variables' domains as ``domains`` holds them.
    """

    const: int
    terms: list[_SumTerm]
    lo: int  # const + the terms' lo: the least value the sum can take
    hi: int  # const + the terms' hi: the greatest
    k: int  # the nonzero constant the key is scaled by
    domains: dict[Var, _Domain]  # the domains of the sum's variables and groups' members

    def group_terms(self) -> list[_SumTerm]:
        return [t for t in self.terms if t.onehot is not None]


class _Pivot(NamedTuple):
    """An equation x = t that rule NZ' can propose (_nz_pivot)."""

    x: Var
    t: P.Poly  # fully reduced, without x
    lossless: bool  # replacing x by t keeps x's domain readable (_nz_lossless)


class _NonzeroRead(NamedTuple):
    """An entry e != 0 of the nonzero index, as it reads under the solved equations."""

    tags: tuple[str, ...]  # what the entry rests on
    poly: P.Poly  # e with the solved variables replaced by their values
    e: P.Poly  # e as the index holds it
    entry: int  # the log entry for e != 0


class _ByInterval(NamedTuple):
    """An affine f shown nonzero by its interval: k * f's integer value lies between two multiples of p."""

    used: list[Var]  # f's variables, each ranged, sorted by name
    k: int  # the nonzero constant f is scaled by
    domains: dict[Var, _Domain]  # the domains of f's variables the interval read


class _ForkProof(NamedTuple):
    """A fork's proof of a case, kept once the fork is gone."""

    log: Log  # the fork's entries the proof rests on, with its Assume leaves (Log.kept)
    root: int  # the proof's entry
    assumed: tuple[int, ...]  # the fork's Assume leaves, in the order of its assumptions


class _NonzeroSplit(NamedTuple):
    """A premise's factors for rules NZ and NZ' (_nonzero_split)."""

    kept: tuple[int, ...]  # positions of the factors not known nonzero
    basis: tuple[str, ...]  # what the dropped factors being nonzero rests on
    proved: list  # (poly, zero key, tags, _ByInterval) of the factors shown nonzero by their interval
    ranged: list  # the variables those intervals read
    # (position, _NonzeroRead or _ByInterval) of each dropped factor that is not a constant
    nonzero: list


@dataclass
class _Premise:
    """One premise, kept as given. Its expansion is computed only when needed."""

    tag: str  # the caller's name for it, reported back in verdicts
    expr: Expr  # the expression exactly as given
    vars: frozenset = frozenset()  # its variables as written
    # A premise a rule derived: the tags of the facts it rests on, reported
    # with its own tag. Empty for the caller's premises.
    basis: tuple[str, ...] = ()
    entry: int = -1  # the log entry for e = 0 (as written): an Input, Name or Assume leaf
    # Everything below is derived from expr under the solved equations, and
    # recomputed when they change (version differs from the solver's).
    version: int = 0
    key: P.Key | None = None  # zero key; None until computed, or if too big
    lead: int = 0  # the reading's leading coefficient: the reading is lead * key
    reading: int | None = None  # the log entry for the reading (_premise_reading)
    key_proof: int | None = None  # the log entry for key = 0 (_key_proof)
    expanded: bool = False  # True once we tried to compute the key
    kvars: set | None = None  # the variables of key
    # The top-level factors as written, their expansions (filled in only as
    # needed), and which ones are sums (rule S). The factors and their
    # variables are syntax, so they never go stale.
    factors: list | None = None  # the expressions of the top-level * chain
    factor_vars: list | None = None  # the variables of each factor, as written
    written_vars: set | None = None  # all of them
    polys: dict = field(default_factory=dict)  # factor position -> Poly (or None)
    sums: list | None = None  # [(factor position, Poly)] for the linear sums
    # Rules NZ and NZ': factor positions kept -> their product (or None if too big)
    kept: dict = field(default_factory=dict)


@dataclass
class _Gated:
    """A gated range g != 0 => lo <= e <= hi (add_gated_range), until rule GR opens it."""

    gate: Expr  # g, as given
    e: Expr  # as given: a bare name, or an expression
    lo: int
    hi: int
    tag: str  # the caller's name for it
    vars: frozenset  # the variables of g and e, as written
    opened: bool = False
    entry: int = -1  # the log entry for the gated range: an Input leaf


@dataclass
class _Equation:
    """A proposed x = t and the state of its checks during add_solved_all.

    A caller's equation (add_solved_all's) waits after a rejection and is
    checked again when something it reads changes; a failed check can first
    start rule C (_check_equation).
    """

    retried: ClassVar[bool] = True

    x: Var
    t: Expr | P.Poly  # caller's expression or a rule's polynomial, before later rewrites
    tag: str
    written: frozenset  # x and the variables of t, as written
    verdict: Verdict | None = None  # the latest check's
    agreed: bool = False  # accepted, and x already had that value
    rechecks: int = 0  # checks after waiting on an Unknown
    skip_c: bool = False  # C pinned for the last check: the next one goes without C
    # What it waits on while rejected: variables and premise ids.
    wait_vars: frozenset = frozenset()
    wait_premises: frozenset = frozenset()

    def substitution_tags(self, proof: Implied) -> tuple[str, ...]:
        """The caller's tag identifies the proof in solved_log."""
        return (self.tag,)


@dataclass(kw_only=True)
class _NZEquation(_Equation):
    """Rule NZ''s proposal: checked as a caller's equation is, but not retried.

    Rejected, it leaves the batch and starts no rule C: its premise proposes
    again, read against the store as it is then, when the work list reads
    it again (_nz_proposals). So a stale pivot is never retried ahead of a
    fresh one, and rule C stays the caller's policy.
    """

    retried: ClassVar[bool] = False
    lossless: bool  # pivot policy at proposal time

    def substitution_tags(self, proof: Implied) -> tuple[str, ...]:
        """An internal equation carries the evidence for its substitution."""
        return tuple(dict.fromkeys((self.tag, *proof.premises, *proof.solved)))


class _PendingProof:
    """The proof of an implies answer, made on first call (PolySolver._goal_proof).

    It keeps the proof of q's key k (a log entry, or a _LazyProof), and
    lead, with q's expansion being lead * k (lead = 0: it expands to 0),
    not the expansion itself.
    ``solved`` holds (x, the log entry for x - t = 0, t) for each solved
    variable q reaches, as they were when q was answered.
    """

    __slots__ = ("defs", "entry", "k", "key_proof", "lead", "q", "solved", "solver", "used")

    def __init__(self, solver, key_proof, q, k, lead, used, defs, solved) -> None:
        self.solver, self.key_proof, self.q, self.k, self.lead = solver, key_proof, q, k, lead
        self.used, self.defs, self.solved = used, defs, solved
        self.entry: int | None = None

    def __call__(self) -> int:
        if self.entry is None:
            self.entry = self._make()
        return self.entry

    def _make(self) -> int:
        s = self.solver
        goal = EqZero(Written.of(self.q))
        defined = [s._var(n) for n in self.used]
        key_proof = s._forced(self.key_proof)
        if not defined and not self.solved:
            if not self.lead:
                return s.log.derive("Zero", goal)
            return s.log.derive("Match", goal, (key_proof,), c=self.lead)
        # q, with the definitions put in and then the solved values, expands
        # to lead * k: Match, then the Rewrites back.
        at = s._match_key(key_proof, self.k, self.lead)
        return s._written_back(at, self.q, defined, self.defs, self.solved, EqZero)


class _LazyProof:
    """A log entry made on first call: a verdict's proof of its key = 0, as most verdicts are never certified, or a record's entry, made only if the record changes (_narrow_domain).

    ``make(*args)`` makes it. ``args`` hold what the rule read of the store
    when it gave the verdict (entries, values, domains), as the store moves
    on and the proof is of that reading.
    """

    __slots__ = ("args", "entry", "make")

    def __init__(self, make: Callable[..., int], *args) -> None:
        self.make, self.args = make, args
        self.entry: int | None = None

    def __call__(self) -> int:
        if self.entry is None:
            self.entry = self.make(*self.args)
            self.make = self.args = None
        return self.entry


class PolySolver:
    """Premises and ranges only grow; an Implied verdict therefore stays valid."""

    def __init__(
        self,
        table: VarTable,
        declared: Iterable[str],
        p: int = BABYBEAR,
        max_terms: int = P.MAX_TERMS,
        constants: bool = True,
        one_hot: bool = True,
        case_split: bool = True,
        case_split_trigger: int = 3,
        nowrap_pins: bool = True,
        integer_bounds: bool = True,
        nonzero_factors: bool = True,
        range_transfer: bool = True,
        query_split: bool = True,
        gated_ranges: bool = True,
        query_split_forks: bool = True,
        case_hull: bool = True,
    ):
        # Rule O's group part needs n < p for a sum of n variables. A key has
        # at most max_terms terms, so this makes it hold.
        if max_terms >= p:
            raise ValueError(f"max_terms ({max_terms}) must be below p ({p})")
        if case_split_trigger < 2:
            raise ValueError(f"case_split_trigger ({case_split_trigger}) must be at least 2")
        self.table = table
        self.p = p
        self.max_terms = max_terms
        # Switches: rule D's pins from x - c (constants), rule D's sets of
        # several values and rule O (one_hot), add_solved's rule C (case_split).
        self._use_constants, self._use_one_hot = constants, one_hot
        self._use_case_split = case_split
        self._use_nowrap_pins = nowrap_pins  # rule S'
        self._use_integer_bounds = integer_bounds  # rule IB
        self._use_nonzero_factors = nonzero_factors  # rule NZ
        self._use_range_transfer = range_transfer  # rule RT
        self._use_query_split = query_split  # rule QC
        self._use_gated_ranges = gated_ranges  # rule GR (off: gated ranges are not kept)
        self._use_qc_forks = query_split_forks  # rule QC's fork tier
        self._use_case_hull = case_hull  # rule H
        # Rule C's policy: which equations start a search (x has a set of
        # this many values). The search itself takes any finite sets.
        self.case_split_trigger = case_split_trigger
        self.declared: frozenset[Var] = frozenset(table.var(n) for n in declared)
        # Every record of the store points at the log entry whose fact it
        # is (proof.py). A fork's log is a child of this one (_assuming).
        self.log = Log()
        self._premises: list[_Premise] = []
        # Premise index for rule N: variable -> ids of the premises that mention it.
        # Built from the syntax alone, so adding a premise costs no expansion.
        self._by_var: dict[Var, list[int]] = defaultdict(list)
        self._domains: dict[Var, _Domain] = {}
        # Verdict caches, keyed by the query's zero key, one for both checks
        # (_decide_cached, _decide_full). Implied: from either check, read by
        # both; it stays true as premises grow. Unknown: written only by the
        # full check, read by both; it may not stay true, so it is cleared on
        # every add.
        self._implied: dict[P.Key, Implied] = {}
        self._unknown: dict[P.Key, Unknown] = {}
        # The cheap check's own verdict on a key whose cached Implied came
        # from the full check (_cheap_check): an Implied stays, an Unknown is
        # cleared with the Unknowns above.
        self._cheap_implied: dict[P.Key, Implied] = {}
        self._cheap_unknown: dict[P.Key, Unknown] = {}
        # Solved equations x = t (add_solved). t is kept fully reduced: it never
        # mentions a solved variable, so one lookup replaces x for good.
        self._solved: dict[Var, P.Poly] = {}
        self._solved_tag: dict[Var, tuple[str, ...]] = {}
        self._solved_entry: dict[Var, int] = {}  # x -> the entry for x - t = 0
        self._zero_entry: int | None = None  # rule Zero's 0 = 0 (_zero_proof)
        # id(Defs) -> (the Defs, f -> its Def leaf); the Defs is held so its id stays its own.
        self._def_entries: dict[int, tuple[Defs, dict[Var, int]]] = {}
        # Variable -> solved variables whose t mentions it (for back-substitution
        # and for finding premises that mention a variable only through t).
        # May list a few extra after cancellations; that costs only time.
        self._occurs_in: dict[Var, set[Var]] = defaultdict(set)
        self._solved_version = 0  # bumped on every substitution; stales premise caches
        # Rule O: variable -> the groups (premise ids) it is a member of.
        self._group_index: dict[Var, set[int]] = defaultdict(set)
        self._group_entry: dict[int, int] = {}  # group (premise id) -> the entry for onehot(...)
        self._new_pins: list[Var] = []  # domains with one value, not yet substituted
        self._pinned_by_constant: set[Var] = set()  # pinned by rule D from x - c
        # The work list's premises while it runs; between runs, what the next
        # one must look at (new premises, and those that ranges and pins changed).
        self._queue: deque[int] | None = None
        self._queued: set[int] = set()
        self._pending: set[int] = set()
        # Its equations, during an add_solved_all call: a heap of the indices
        # to check, and the rejected ones, indexed by what they wait on.
        self._eqs: list[_Equation] = []
        self._eq_ready: list[int] = []
        self._eq_queued: set[int] = set()
        self._waiting: set[int] = set()
        self._waiting_on_var: dict[Var, set[int]] = defaultdict(set)
        self._waiting_on_premise: dict[int, set[int]] = defaultdict(set)
        self.premises_expanded = 0  # premise keys computed (rule N)
        self.premises_split = 0  # premises split into factors (rule S)
        self.solved_accepted = 0  # caller equations accepted (also values equal to a pin)
        self.solved_agreed = 0  # of those, x already had that value: nothing changed
        self.solved_rejected = 0  # equations whose last check failed
        self.solved_rechecks = 0  # checks of an equation put back after a reject
        self.solved_on_retry = 0  # of the accepted, those rejected first
        self.constants_solved = 0  # variables pinned by a premise x - c
        self.pinned = 0  # variables pinned otherwise (a collapsed domain)
        self.propagate_pins: list[int] = []  # variables pinned by each propagate() call
        self.case_splits = 0  # groups rule C searched
        self.case_split_nodes = 0  # values it tried, over all its searches
        self.case_split_capped = 0  # groups or searches over the caps
        self.case_split_unsat = 0  # searches with no fit: the premises contradict each other
        self.case_split_seconds = 0.0  # its own time
        self.nowrap_pins = 0  # variables rule S' pinned
        self.integer_bound_narrowings = 0  # domains rule IB narrowed
        self.integer_bound_contradictions = 0  # premises IB found to have no model
        self.integer_bound_open_ends = 0  # variables IB's open end gave a range
        self._integer_bound_rounds: dict[int, int] = defaultdict(int)  # per premise, for the cap
        self.nonzero_factor_equations = 0  # accepted proposals from rule NZ'
        self.nonzero_factor_domains = 0  # domains rule NZ' narrowed (a kept product in one variable)
        self.nonzero_factor_unproposable = 0  # kept products NZ' found no variable to solve for
        self.nonzero_factor_lossy = 0  # of NZ''s equations, those whose x's range moved to a fresh name
        self.nonzero_factor_rejected = 0  # proposals NZ' made that the check did not prove
        self.nonzero_factor_answers = 0  # queries rule NZ proved
        self.nonzero_facts = 0  # entries rule NZ' put into the nonzero index
        self.nonzero_factor_contradictions = 0  # premises all of whose factors are nonzero
        self.ranges_carried = 0  # domains rule RT carried over to a solved value
        self.query_splits = 0  # groups rule QC searched for a query
        self.query_split_proved = 0  # queries it proved
        self.query_split_nodes = 0  # values its searches tried
        self.query_split_capped = 0  # groups or searches over the caps
        self.query_split_unsat = 0  # groups with no case: the premises contradict each other
        self.query_split_forks = 0  # forks rule QC made for a case the cheap check missed
        self.query_split_fork_proved = 0  # of those, forks that proved q or had no model
        self.case_hulls = 0  # variables rule H gave a range
        self.case_hull_tries = 0  # variables it tried (a group searched)
        self._hull_tried: set[tuple[Var, int]] = set()  # (y, solved version) tried
        # Rule NZ''s candidates: premises whose kept product has two or more
        # variables. add_solved_all proposes their equations (_nz_proposals).
        self._nz_pending: set[int] = set()
        # Fresh names (add_range_of's #range:, RT's #carried:): IB's open end
        # reads only premises that mention one (a policy, _propagate_premise).
        self._fresh: set[Var] = set()
        self._fresh_names: set[str] = set()  # their names, for a goal's check (_no_internal_names)
        # Each internal name r -> the id of its premise r - e. One
        # expression gets one name: e as it reads now -> its name, read
        # again when the solved equations change (_name_of).
        self._name_premise: dict[Var, int] = {}
        self._names_by_e: dict[tuple, Var] = {}
        self._names_read_at = -1  # the solved version _names_by_e was read at
        # Numbers the suffixes of names made in forks; a solver and its
        # forks share it, so no name stands for two expressions in the
        # logs of one fork tree (_new_name).
        self._name_count: Iterator[int] = itertools.count(1)
        # Each Name leaf's id -> its name r, for every name made in this
        # solver and its forks (shared with them, as the ids are): Define
        # discharges the leaf on an answer (_defined).
        self._name_leaves: dict[int, Var] = {}
        # An answer's proof -> the same with each internal name it rests
        # on discharged (_defined); and each leaf's names, as the side
        # condition of Define reads them (_leaf_names).
        self._defined_roots: dict[int, int] = {}
        self._names_in_leaf: dict[int, frozenset[str]] = {}
        self._nz_index_keys: set[P.Key] = set()  # the zero keys NZ' put into the index
        # Gated ranges (add_gated_range), and for rule GR's trigger: variable ->
        # the closed ones whose gate mentions it (as written, or as last read),
        # and the closed ones to test once no premise is left.
        self._gated: list[_Gated] = []
        self._gates_by_var: dict[Var, set[int]] = defaultdict(set)
        self._gates_to_test: set[int] = set()
        self.gated_ranges = 0  # gated ranges kept
        self.gated_ranges_opened = 0  # of those, opened by rule GR
        self.gated_ranges_opened_in_forks = 0  # opened in forks, while they were made
        # Closed gated ranges whose g - 1 = 0 the cheap check proved, but in
        # which no variable occurs only as c * y: GR does not open them.
        self.gated_ranges_declined = 0
        # Their indices in _gated -> g as it read then: GR tests one again
        # only once g reads otherwise.
        self._gates_declined: dict[int, P.Poly] = {}
        self.forks = 0  # child solvers made for rules I and QC
        # Inverse atoms (poly.py): I -> the monic polynomial D it is the
        # inverse of, and D's zero key -> I. A definition only: it says
        # nothing about D being nonzero (that is the nonzero index). No
        # premise, solved value or domain mentions an atom. Shared with forks.
        self._inverse_of: dict[Var, P.Poly] = {}
        self._atom_for: dict[P.Key, Var] = {}
        # Polynomials known nonzero, with the tags they rest on: the factors
        # rule NZ' proved nonzero by their interval, and in a fork the != 0
        # assumptions of rule I. Rules U, I, NZ and NZ' read them, and
        # in a fork so do the domains and rule D's nonzero factors.
        self._nonzero: list[tuple[P.Poly, tuple[str, ...], int]] = []  # (e, tags, entry for e != 0)
        # _nonzero_keys, with the (solved version, index size) it was read at.
        self._nonzero_keys_cache: tuple[tuple[int, int] | None, dict] = (None, {})
        # (an index entry, the entries of the solved equations it was read
        # under) -> the entry for its reading (_nonzero_entry).
        self._nonzero_readings: dict[tuple[int, tuple[int, ...]], int] = {}
        self._nonzero_consts: dict[int, int] = {}  # c -> the entry for c != 0 (NonzeroConst)
        self._full_ranges: dict[Var, int] = {}  # v -> the entry for 0 <= v <= p - 1 (FullRange)
        self._i_depth = 0  # how many rule I forks deep this solver is
        self._assumed: tuple[int, ...] = ()  # a fork's Assume leaves: its assumptions, in order
        # (tag, last verdict, agreed with x's value) per equation, in call order
        self.solved_log: list[tuple[str, Verdict, bool]] = []

    # ------------------------------------------------------------ inputs

    def add_premise(self, e: Expr, tag: str) -> None:
        """Assert ``e = 0``. Trusted: the caller vouches for it.

        A premise that mentions one variable x as written gives x's domain at
        once (rule D). The work list reads it again, as it reads any premise:
        one with more variables can mention only x after a pin.
        """
        self._add_premise(e, tag)

    def _add_premise(
        self, e: Expr, tag: str, basis: tuple[str, ...] = (), entry: int | None = None
    ) -> int:
        """add_premise, also for a premise a rule derived (``basis``: what it rests on).

        ``entry`` is the log entry for e = 0: a Name or Assume leaf, or a
        parent's entry in a fork. Without one, e is the caller's: an Input
        leaf (a Hole, if it has a basis). The premise goes on the work list:
        into the run if one is going on, else into the next one. Returns its
        id.
        """
        vs = self._declared_vars(e, "premise")
        if entry is None:
            fact = EqZero(Written.of(e))
            if basis:
                entry = self._hole(fact, (tag, *basis))
            else:
                entry = self.log.leaf("Input", fact, tag=tag)
        idx = len(self._premises)
        prem = _Premise(tag, e, frozenset(vs), basis, entry=entry)
        self._premises.append(prem)
        # Index by the variables as written. Rules N and S expand a premise
        # only when a query first needs it.
        for v in vs:
            self._by_var[v].append(idx)
        self._enqueue([idx])
        self._unknown.clear()  # an earlier Unknown might now be provable
        self._cheap_unknown.clear()
        if len(prem.vars) == 1 and vs[0] not in self._solved:
            self._rule_d(idx, vs[0])
            self._substitute_pins()
        return idx

    def add_range(self, x: str, lo: int, hi: int, tag: str) -> None:
        """Assert ``lo <= x <= hi``; a second range on x intersects with the first.

        If the bounds meet, x is replaced by that value from now on.
        """
        if not 0 <= lo <= hi < self.p:
            raise ValueError(f"bad range [{lo}, {hi}] for {x}")
        (v,) = self._declared_vars(x, "range")
        given = self.log.leaf("Input", Range(self._var_term(v), lo, hi), tag=tag)
        self._add_range(v, lo, hi, tag, given)

    def _add_range(self, v: Var, lo: int, hi: int, tag: str, entry: int | Callable[[], int]) -> None:
        """Narrow v's domain to [lo, hi], ``entry`` being the log entry for that fact (or what makes it)."""
        self._narrow_domain(v, lo, hi, [tag], entry=entry)
        self._substitute_pins()

    def add_range_of(self, e: Expr, lo: int, hi: int, tag: str) -> str:
        """Assert ``lo <= e <= hi`` for an expression; return the name that holds the range.

        A bare name gets the range itself (add_range). Otherwise e's name r
        holds it: a new variable named after ``tag`` (_new_name), declared
        with the premise r - e = 0 and the range lo <= r <= hi, both under
        ``tag``; or, if e (as it reads now) has a name already, that name,
        whose range narrows to [lo, hi]. r is a name for e: every model
        extends by r := e, so the premise removes no model, and the range
        on r is the caller's fact about e. Rules read it like any premise
        and range; rule IB, e.g., narrows e's variables from it. Queries
        never mention r (it is not the caller's). The entries: the caller's
        range, an Input leaf; for a new name, the Name leaf r - e = 0 and
        Rewrite with it, which is r's range; for e's name, the caller's
        range read under the solved equations, then Rewrite with the
        name's premise as it reads now, and Narrow's Meet.
        """
        if isinstance(e, str):
            self.add_range(e, lo, hi, tag)
            return e
        if not 0 <= lo <= hi < self.p:
            raise ValueError(f"bad range [{lo}, {hi}] for {tag}")
        vs = self._declared_vars(e, "range")  # e's variables must be the caller's
        given = self.log.leaf("Input", Range(Written.of(e), lo, hi), tag=tag)
        try:
            now = P.expand(e, self._plain, self.p, self.max_terms)
        except P.ExpansionLimit:
            now = None
        named = None if now is None else self._name_of(now)
        if named is not None:
            r, i = named
            values = self._solved_values(vs)

            def moved() -> int:
                # e in [lo, hi] reads as e' in [lo, hi], and r - e' = 0 turns that into r in [lo, hi].
                on_e = self._read_under(
                    given, e, values, lambda w: Range(w, lo, hi), Range(P.freeze(now), lo, hi)
                )
                fact = Range(self._var_term(r), lo, hi)
                return self._rewrite_chain(on_e, [((r, self._premise_reading(i)), fact)])

            self._add_range(r, lo, hi, tag, moved)
            return self.table.name(r)
        r, named = self._declare_name(f"#range:{tag}", e, tag, now)
        # r - e = 0 and e in [lo, hi] give r in [lo, hi], r's first record.
        moved = self._rewrite_chain(given, [((r, named), Range(self._var_term(r), lo, hi))])
        self._store_domain(r, _Domain(lo, hi, None, [tag], moved, None), None)
        self._substitute_pins()
        return self.table.name(r)

    def add_gated_range(self, g: Expr, e: Expr, lo: int, hi: int, tag: str) -> None:
        """Assert ``g != 0 => lo <= e <= hi``. Trusted: the caller vouches for it.

        Kept closed until rule GR shows g nonzero; ``lo <= e <= hi`` is then
        stored on e as it reads then: a variable's domain, or e's name (a
        new one is ``#gated:<tag>``). Read by the work list (propagate,
        add_solved_all), as a premise is. With the switch off, nothing is
        kept: leaving out a fact is sound.
        """
        if not 0 <= lo <= hi < self.p:
            raise ValueError(f"bad range [{lo}, {hi}] for {tag}")
        vs = frozenset(self._declared_vars(g, "gate") + self._declared_vars(e, "range"))
        if not self._use_gated_ranges:
            return
        if any(gr.tag == tag for gr in self._gated):
            raise ValueError(f"gated range {tag} is already given")
        given = self.log.leaf("Input", Gated(Written.of(g), Written.of(e), lo, hi), tag=tag)
        self._add_gated(_Gated(g, e, lo, hi, tag, vs, entry=given))
        self.gated_ranges += 1

    def _add_gated(self, gr: _Gated) -> None:
        """Keep the closed gated range ``gr``; GR tests it once no premise is left."""
        gi = len(self._gated)
        self._gated.append(gr)
        for v in variables(gr.gate):
            self._gates_by_var[self._var(v)].add(gi)
        self._gates_to_test.add(gi)

    def _declare_name(
        self, base: str, e: Expr, tag: str | None, now: P.Poly | None, expanded: bool = False
    ) -> tuple[Var, int]:
        """Declare a new name r for e with the premise r - e.

        It is a name for e: every model extends by r := e, so the premise
        removes no model. Queries never mention it. ``base`` is the readable
        stem of r's name, which gets a suffix in a fork (_new_name). ``now``
        is e as it reads now, expanded (None if too big): r is its name from
        now on (_name_of). The premise's tag is ``tag``, or r's name if None.
        r's Name leaf is r - e = 0 with e as written, or with ``expanded``
        r - now = 0. Returns r and that leaf.
        """
        r = self._new_name(base)
        name = self.table.name(r)
        tag = name if tag is None else tag
        written = [name, "-", e]
        fact = EqZero(self._minus(r, now)) if expanded else EqZero(Written.of(written))
        entry = self.log.leaf("Name", fact, tag=tag)
        self._name_leaves[entry] = r
        self._name_premise[r] = self._add_premise(written, tag, entry=entry)
        if now is not None and self._names_read_at == self._solved_version:
            self._names_by_e.setdefault(P.freeze(now), r)
        return r, entry

    def _new_name(self, base: str) -> Var:
        """A new internal name, declared here: ``base``, or ``base@k`` in a fork or if base is declared.

        k comes from a counter that this solver shares with its forks, so a
        fork's name is never its parent's or a sibling fork's: no name
        stands for two expressions in one tree of forks, whose logs read
        their parents' entries.
        """
        name = None if self._in_fork() else base
        while name is None or self.table.var(name) in self.declared:
            name = f"{base}@{next(self._name_count)}"
        v = self.table.var(name)
        self.declared = self.declared | {v}
        self._fresh.add(v)
        self._fresh_names.add(name)
        return v

    def _name_of(self, e: P.Poly) -> tuple[Var, int] | None:
        """e's name r and the id of its premise r - e, if e has one; else None.

        ``e`` is expanded under the solved equations. A name is e's if its
        premise reads r - e now, and r is not solved. The index is read
        again when the solved equations have changed since it was last.
        """
        if self._names_read_at != self._solved_version:
            self._names_by_e = {}
            for r, i in self._name_premise.items():
                if r in self._solved:
                    continue
                try:
                    now = P.expand(self._premises[i].expr[2], self._plain, self.p, self.max_terms)
                except P.ExpansionLimit:
                    continue
                self._names_by_e.setdefault(P.freeze(now), r)
            self._names_read_at = self._solved_version
        r = self._names_by_e.get(P.freeze(e))
        return None if r is None else (r, self._name_premise[r])

    @staticmethod
    def _var_term(v: Var) -> tuple:
        """The variable v as a frozen polynomial, for a fact about v."""
        term = _VAR_TERMS.get(v)
        if term is None:
            term = _VAR_TERMS[v] = P.freeze(P.var_poly(v))
        return term

    def _hole(self, fact: Fact, tags: Iterable[str], site: str | None = None) -> int:
        """A Hole leaf for ``fact``, resting on what ``tags`` name.

        For the write methods (_narrow_domain, _substitute, _add_premise),
        whose caller is the rule that has not recorded its step: the Hole is
        named after it. A rule that makes a Hole itself passes ``site``.
        """
        if site is None:
            site = sys._getframe(2).f_code.co_name
        return self.log.hole(fact, site, tags)

    def _rewrite_chain(self, entry: int, steps: Iterable[tuple[tuple[Var, int], Fact]]) -> int:
        """A chain of Rewrites from ``entry``; the log entry for its last fact.

        Each step is ((x, the log entry for x - t = 0), the fact it
        concludes): Rewrite of the fact so far by that one equation.
        Returns ``entry`` if there are no steps.
        """
        for (x, eq), fact in steps:
            entry = self.log.derive("Rewrite", fact, (eq, entry), x=Variable(x))
        return entry

    def _solved_values(self, vs: Iterable[Var]) -> tuple[tuple[Var, int, P.Poly], ...]:
        """(x, the log entry for x - t = 0, t) for each solved x among ``vs``, by id: what reads them now."""
        return tuple((v, self._solved_entry[v], self._solved[v]) for v in sorted(vs) if v in self._solved)

    def _read_under(
        self,
        entry: int,
        written: Expr,
        values: tuple[tuple[Var, int, P.Poly], ...],
        kind: Callable[[Written], Fact] = EqZero,
        last: Fact | None = None,
    ) -> int:
        """From ``entry``, of the fact ``kind`` of ``written``, the log entry for it with ``values`` put in.

        ``values`` holds (x, the log entry for x - t = 0, t) for solved
        variables of ``written``, whose values mention none of them. One
        Rewrite each: the j-th concludes ``kind`` of ``written`` with x_1,
        ..., x_j replaced by their values, written out; the last concludes
        ``last`` instead, if given (the same fact, expanded). ``entry`` if
        ``values`` is empty.
        """
        if not values:
            return entry
        upto = values if last is None else values[:-1]
        facts: list[Fact] = [
            kind(Written(e)) for e in self._written_steps(written, [(x, t) for x, _, t in upto])
        ]
        if last is not None:
            facts.append(last)
        return self._rewrite_chain(entry, zip(((x, eq) for x, eq, _ in values), facts, strict=True))

    def _read_back(
        self,
        entry: int,
        written: P.Poly,
        values: tuple[tuple[Var, int, P.Poly], ...],
        kind: Callable[[Term], Fact],
    ) -> int:
        """From ``entry``, of the fact ``kind`` of ``written`` with ``values`` put in, the log entry for it as written.

        The reverse of _read_under: ``values`` holds (x, the log entry for
        x - t = 0, t) for the solved variables of ``written``, and one
        Rewrite each, the last first, writes x back: the step for x_j
        concludes ``kind`` of ``written`` with x_1, ..., x_{j-1} replaced
        (written out), and the last ``kind`` of ``written`` itself.
        ``entry`` if ``values`` is empty.
        """
        if not values:
            return entry
        between = self._written_steps(self._poly_expr(written), [(x, t) for x, _, t in values[:-1]])
        facts = [kind(P.freeze(written)), *(kind(Written(e)) for e in between)]
        steps = [((x, eq), facts[j]) for j, (x, eq, _) in reversed(list(enumerate(values)))]
        return self._rewrite_chain(entry, steps)

    def _written_steps(self, e: Expr, values: Iterable[tuple[Var, P.Poly]]) -> list[Expr]:
        """``e`` with the variables of ``values`` replaced by their values, one more each time.

        ``values`` holds (x_j, t_j) pairs; the j-th expression has x_1, ...,
        x_j replaced, each t_j written out over names. Nothing is expanded.
        """
        out = []
        for x, t in values:
            e = _replace_name(e, self.table.name(x), self._poly_expr(t))
            out.append(e)
        return out

    def add_solved(self, x: str, t: Expr, tag: str) -> Verdict:
        """add_solved_all with the one equation ``x = t``."""
        return self.add_solved_all([(x, t, tag)])[0]

    def add_solved_all(self, eqs: Iterable[tuple[str, Expr, str]]) -> list[Verdict]:
        """Check each ``x = t`` (given as ``(x, t, tag)``); replace x by t once implied.

        Each x must be declared. A check is an ordinary query of x - t
        against the current state, run by the work list after its premises
        are done, lowest index first. On Implied, x is replaced by t in the
        premises (as the rules see them), in earlier solved equations and in
        all later queries, and D and O look at the premises that changed. If
        x is already solved (e.g. pinned), the query compares its value with
        t, and an Implied verdict changes nothing. If the check is Unknown
        and x has a set of case_split_trigger values, rule C searches x's
        group (any variables with finite sets, within the cap); if that
        pins anything, x = t is checked again (C's pins stay either way). An
        equation still Unknown waits, and is checked again when one of its
        variables, or a premise that mentions one, is rewritten or has a
        domain narrowed; in this call only. Rejected in the end costs
        completeness only. An Implied verdict names the solved equations that
        rewrote x - t, so an equation that agrees with a pin from C names the
        premises behind it. Returns the last verdict of each, in order, and
        logs them in ``solved_log`` with whether x already had that value.

        Rule NZ' proposes its own equations only here, after the caller's
        (_run_queue): when no premise and no caller equation is ready, it
        proposes one, and a caller equation it wakes is checked first again.
        add_solved_all([]) is the call for a caller with no equations: it
        lets NZ' propose.
        """
        batch = []
        for x, t, tag in eqs:
            (xv,) = self._declared_vars(x, "solved variable")
            vs = self._declared_vars(t, "solved value")
            batch.append(_Equation(xv, t, tag, frozenset((xv, *vs))))
        self._eqs = batch  # rule proposals append after all caller equations
        self._eq_ready = list(range(len(batch)))  # sorted, so already a heap
        self._eq_queued = set(self._eq_ready)
        try:
            self._run_queue(propose=True)
        finally:
            self._eqs, self._eq_ready, self._eq_queued = [], [], set()
            self._waiting.clear()
            self._waiting_on_var.clear()
            self._waiting_on_premise.clear()
        verdicts = []
        for e in batch:
            if isinstance(e, _NZEquation):
                if isinstance(e.verdict, Implied):
                    self.nonzero_factor_equations += 1
                    self.nonzero_factor_lossy += not e.lossless and not e.agreed
                else:
                    self.nonzero_factor_rejected += 1
                continue
            self.solved_rechecks += e.rechecks
            if isinstance(e.verdict, Implied):
                self.solved_accepted += 1
                self.solved_agreed += e.agreed
                self.solved_on_retry += e.rechecks > 0
            else:
                self.solved_rejected += 1
            self.solved_log.append((e.tag, e.verdict, e.agreed))
            verdicts.append(e.verdict)
        return verdicts

    def _check_equation(self, j: int) -> None:
        """One check of equation j, for the work list: accept it, or let it wait (if retried)."""
        e = self._eqs[j]
        if isinstance(e.verdict, Unknown):
            e.rechecks += 1
        verdict = self._check_solved(e)
        if (
            isinstance(verdict, Unknown)
            and e.retried
            and not e.skip_c
            and self._use_case_split
            and e.x not in self._solved
            and self._starts_search(e.x)
            and self._rule_c(e.x)
        ):
            # Check again once C's pins are substituted and their premises read.
            e.skip_c = True
            self._ready(j)
            return
        e.skip_c = False
        if (
            isinstance(verdict, Unknown)
            and e.retried
            and self._use_case_hull
            and self._use_integer_bounds  # H reads each case with IB's open end
            and self._rule_h(e)
        ):
            # Check again once the work list has read the new ranges.
            self._ready(j)
            return
        e.verdict = verdict
        if isinstance(verdict, Unknown) and e.retried:
            self._wait(j)

    def _check_solved(self, e: _Equation) -> Verdict:
        """Rules N, S and NZ on x - t; if Implied and x is unsolved, replace x by t."""
        try:
            if isinstance(e.t, dict):
                rhs = e.t if e.written.isdisjoint(self._solved) else self._apply_solved(e.t)
            else:
                rhs = P.expand(e.t, self._plain, self.p, self.max_terms)
        except P.ExpansionLimit:
            return Unknown("expansion limit", "expansion-limit")
        lhs = self._solved.get(e.x)
        already_solved = lhs is not None
        if lhs is None:
            lhs = P.var_poly(e.x)
            if rhs != lhs and e.x in P.variables_of(rhs):
                return Unknown(f"{self.table.name(e.x)} occurs in its own value", "not-solved")
        diff = P.add(lhs, rhs, self.p, -1)
        dkey = P.zkey(diff, self.p)
        verdict = self._decide(dkey)
        if not isinstance(verdict, Implied):
            if already_solved:
                return Unknown(f"{self.table.name(e.x)} is already solved", "already-solved")
            return verdict
        verdict = self._with_solved_tags(verdict, e.written)  # before x is solved
        if already_solved or rhs == lhs:
            e.agreed = True
            return verdict
        # The check proved x - rhs's key = 0; the record is x - rhs = 0. Its
        # proof is made now, from the store the check read.
        lead = diff[dkey[0][0]] if diff else 0
        proof = self._forced(verdict.proof)
        entry = None if proof is None else self._match_key(proof, dkey, lead)
        try:
            self._substitute(e.x, rhs, e.substitution_tags(verdict), entry)
        except P.ExpansionLimit:
            return Unknown("expansion limit (back-substitution)", "expansion-limit")
        return verdict

    def _with_solved_tags(self, verdict: Implied, vs: Iterable[Var]) -> Implied:
        """``verdict``, also naming the solved equations of the variables ``vs``."""
        solved = set(verdict.solved) | set(self._solved_tags(vs))
        return replace(verdict, solved=tuple(sorted(solved)))

    def _substitute(
        self, xv: Var, rhs: P.Poly, tags: tuple[str, ...], entry: int | None = None
    ) -> None:
        """Replace x by rhs from now on; rhs is fully reduced and does not mention x.

        Earlier solved values that mention x get x replaced too, so every value
        stays free of solved variables; such a value then rests on x's
        equation as well, so its tags take ``tags`` too. They are all
        computed before anything changes, so an expansion limit leaves no
        trace. The premises that mention x read differently now, so the work
        list looks at them again, and at the waiting equations that read them
        or x. If rhs has variables, rule RT then carries x's domain over to
        rhs. ``entry`` is the log entry for x - rhs = 0; without one, a Hole
        is made for it, named after the caller. A value rewritten by x's gets
        a Rewrite entry from x's equation and its own.
        """
        # Taken before x is replaced: afterwards _occurs_in no longer lists it.
        again = self._coi_premise_ids(xv)

        def by_rhs(v: Var) -> P.Poly | None:
            return rhs if v == xv else None

        updated = {
            y: P.substitute(self._solved[y], by_rhs, self.p, self.max_terms)
            for y in self._occurs_in.get(xv, ())
        }
        if entry is None:
            entry = self._hole(EqZero(self._minus(xv, rhs)), tags)
        self._occurs_in.pop(xv, None)
        for y, value in updated.items():
            if value != self._solved[y]:
                self._solved_tag[y] = tuple(dict.fromkeys((*self._solved_tag[y], *tags)))
                fact = EqZero(self._minus(y, value))
                self._solved_entry[y] = self._rewrite_chain(
                    self._solved_entry[y], [((xv, entry), fact)]
                )
            self._solved[y] = value
            for v in P.variables_of(value):
                self._occurs_in[v].add(y)
        self._solved[xv] = rhs
        self._solved_tag[xv] = tags
        self._solved_entry[xv] = entry
        for v in P.variables_of(rhs):
            self._occurs_in[v].add(xv)
        self._solved_version += 1  # premise keys and splits are now stale
        self._unknown.clear()  # an earlier Unknown might now be provable
        self._cheap_unknown.clear()
        self._enqueue(again)
        self._wake(again, (xv,))
        if self._use_range_transfer and xv in self._domains and P.variables_of(rhs):
            self._rule_rt(xv, rhs, tags)

    def _minus(self, x: Var, t: P.Poly) -> tuple:
        """x - t, frozen: the polynomial of the fact x - t = 0."""
        return P.freeze(P.add(P.var_poly(x), t, self.p, -1))

    def _rule_rt(self, x: Var, t: P.Poly, tags: tuple[str, ...]) -> None:
        """Rule RT: x = t was just accepted, so x's domain carries over to t.

        Uses: x's domain (a range lo <= x <= hi, maybe a finite set) and the
        solved equation x = t (``tags``). After the substitution no premise
        mentions x, so no rule would read that domain again.
        Changes the store (tags: x's domain and the solved equation):
        - t = y + b or t = b - y: y's domain narrows to x's, shifted
          (y = x - b) or mirrored (y = b - x). A finite set carries over
          value by value (Rewrite, Invert); a range only if the moved range
          does not wrap around p (y is x - b as an integer only then), by
          Interval, ExactZero and IntBound.
        - any other affine t: a new name r for t, declared here, with the
          premise r - t, x's range and x's set if it has one: r is a name
          for t, so every model extends by r := t. Each record moves onto
          r by two Rewrites, x - t = 0 then r - t = 0. Rule IB reads it.
          If t has a name r already, x's set (its range, if it has none)
          narrows r's instead, by the same two Rewrites, the second with
          r's premise as it reads now.
        Example: x a byte and x = y: y is a byte.
        """
        d = self._domains[x]
        why = [*d.tags, *tags]
        single = self._rt_single(t)
        if single is not None:
            y, a, b = single
            moved = self._rt_move(d, a, b)
            if moved is not None:
                lo, hi, values = moved

                def carried() -> int:
                    # x - t = 0 turns x's set D into t in D, and Invert with
                    # t = a*y + b gives y's. A range moves by IntBound.
                    if values is None:
                        return self._transfer_range_entry(x, t, y, lo, hi, why)
                    eq, on_t = (x, self._solved_entry[x]), P.freeze(t)
                    on_t = self._rewrite_chain(d.set_entry, [(eq, InSet(on_t, d.values))])
                    fact = InSet(self._var_term(y), values)
                    return self.log.derive("Invert", fact, (on_t,), a=a, b=b)

                self.ranges_carried += self._narrow_domain(y, lo, hi, why, values, entry=carried)
            return
        if any(m != () and (len(m) != 1 or m[0][1] != 1) for m in t):
            return  # not affine: nothing reads a range on it
        named = self._name_of(t)
        if named is not None:
            # t has a name r: x's domain narrows r's, read through r's
            # premise as it reads now, r - t = 0. With a set, the set's
            # narrowing gives the range too.
            r, i = named

            def onto_name() -> int:
                eqs = ((x, self._solved_entry[x]), (r, self._premise_reading(i)))
                terms = (P.freeze(t), self._var_term(r))
                if d.values is None:
                    entry, facts = d.range_entry, [Range(e, d.lo, d.hi) for e in terms]
                else:
                    entry, facts = d.set_entry, [InSet(e, d.values) for e in terms]
                return self._rewrite_chain(entry, zip(eqs, facts, strict=True))

            self.ranges_carried += self._narrow_domain(r, d.lo, d.hi, why, d.values, entry=onto_name)
            return
        r, named = self._declare_name(
            f"#carried:{self.table.name(x)}", self._poly_expr(t), None, t, expanded=True
        )

        # x - t = 0 turns a fact about x into one about t, and r - t = 0
        # turns that into one about r: x's range, and x's set if it has one.
        eqs, on_t, on_r = ((x, self._solved_entry[x]), (r, named)), P.freeze(t), self._var_term(r)

        def onto_r(entry: int, fact: Callable[[tuple], Fact]) -> int:
            return self._rewrite_chain(entry, zip(eqs, (fact(on_t), fact(on_r)), strict=True))

        range_entry = onto_r(d.range_entry, lambda e: Range(e, d.lo, d.hi))
        set_entry = None if d.values is None else onto_r(d.set_entry, lambda e: InSet(e, d.values))
        # r is new, so these are its first records. A pin waits in _new_pins
        # for the caller's _substitute_pins.
        self._store_domain(r, _Domain(d.lo, d.hi, d.values, why, range_entry, set_entry), None)
        self.ranges_carried += 1

    def _transfer_range_entry(
        self, x: Var, t: P.Poly, y: Var, lo: int, hi: int, tags: list[str]
    ) -> int:
        """Rule RT's range [lo, hi] for y, from x's range and x - t = 0 with t = a*y + b, a = 1 or -1: its log entry.

        e = x - t has y's coefficient -a; for a = 1, Match by -1 turns
        e = 0 into -e = 0, so that y's weight is 1. Interval over x's range
        and y's (FullRange if y has none) puts N(e) inside (-p, p), and
        ExactZero gives N(e) = 0. Interval of the rest r = e - y and
        IntBound give y's range. When the moved range [lo, hi] does not
        wrap around p, as for every range rule RT moves, both hold and the
        range is [lo, hi]; a Hole would stand for it otherwise.
        """
        p = self.p
        at, e = self._solved_entry[x], dict(self._minus(x, t))
        if e[((y, 1),)] != 1:
            e = P.scale(e, p - 1, p)
            at = self.log.derive("Match", EqZero(P.freeze(e)), (at,), c=p - 1)
        interval, lo_e, hi_e = self._interval_entry(e)
        if -p < lo_e and hi_e < p:
            exact = self.log.derive("ExactZero", IntRange(P.freeze(e), 0, 0), (at, interval))
            rest, lo_r, hi_r = self._interval_entry({m: c for m, c in e.items() if m != ((y, 1),)})
            if (max(0, -hi_r), min(p - 1, -lo_r)) == (lo, hi):
                fact = Range(self._var_term(y), lo, hi)
                return self.log.derive("IntBound", fact, (exact, rest), x=Variable(y), w=1)
        return self._hole(Range(self._var_term(y), lo, hi), tags, "_rule_rt")

    def _rt_single(self, t: P.Poly) -> tuple[Var, int, int] | None:
        """(y, a, b) if t = a*y + b with a = 1 or -1 (p - 1): the t rule RT moves a domain onto exactly."""
        lin = [(m, a) for m, a in t.items() if m != ()]
        if len(lin) != 1:
            return None
        ((m, a),) = lin
        if len(m) != 1 or m[0][1] != 1 or a not in (1, self.p - 1):
            return None
        return m[0][0], a, t.get((), 0)

    def _rt_move(
        self, d: _Domain, a: int, b: int
    ) -> tuple[int, int, frozenset[int] | None] | None:
        """x's domain d moved through x = a*y + b onto y, as (lo, hi, values); None if it does not carry.

        a = 1 gives y = x - b, a = -1 gives y = b - x. A finite set carries
        value by value, always. A range carries only if the moved range does
        not wrap around p (b read as a signed integer): y is x - b (or b - x)
        as an integer only then. Rule RT moves domains with it, and rule
        NZ''s pivot policy asks whether RT would (_nz_lossless).
        """
        p = self.p
        if d.values is not None:
            values = frozenset((v - b if a == 1 else b - v) % p for v in d.values)
            return min(values), max(values), values
        beta = _signed(b, p)
        lo, hi = (d.lo - beta, d.hi - beta) if a == 1 else (beta - d.hi, beta - d.lo)
        return (lo, hi, None) if 0 <= lo and hi < p else None

    def _narrow_domain(
        self,
        v: Var,
        lo: int,
        hi: int,
        tags: list[str],
        values: frozenset[int] | None = None,
        entry: int | Callable[[], int] | None = None,
    ) -> bool:
        """Narrow v's domain by lo <= v <= hi, or by v in ``values`` if given; True if it narrowed.

        The rules D, O and C change the store only through this, and
        ``tags`` names what they read. ``entry`` is the log entry for the
        given fact (the range, or with ``values`` the finite set), or a
        function that makes it, called only if the domain changes; without
        one, a Hole is made for it, named after the caller. With ``values``,
        lo and hi are a range holding them, and are not read. The new
        records' entries:
        - a range, v with no set: the Meet of v's range (FullRange if v has
          none) and the given range;
        - a range, v with a set: Filter keeps the values of v's set in the
          given range, and Hull of that is v's range;
        - a set: MeetSet of v's set, if v has one, and the given set; then
          Filter keeps the values in v's range (FullRange if v has none),
          and Hull of that is v's range.
        An empty result means the premises contradict each other; the
        domain is then left as it was. When one value is left, v is queued for
        _substitute_pins (the listener).
        """
        old = self._domains.get(v)
        has_set = old is not None and old.values is not None
        olo, ohi = (old.lo, old.hi) if old is not None else (0, self.p - 1)
        if values is None and not has_set:
            new_lo, new_hi = max(lo, olo), min(hi, ohi)
            if new_lo > new_hi or old is not None and (new_lo, new_hi) == (olo, ohi):
                return False
            kept = None
        else:
            if values is None:
                kept = frozenset(x for x in old.values if lo <= x <= hi)
            else:
                met = old.values & values if has_set else values
                kept = frozenset(x for x in met if olo <= x <= ohi)
            if not kept or has_set and kept == old.values:
                return False
            new_lo, new_hi = min(kept), max(kept)
        term = self._var_term(v)
        if entry is None:
            entry = self._hole(Range(term, lo, hi) if values is None else InSet(term, values), tags)
        elif callable(entry):
            entry = entry()
        if old is not None:
            known = old.range_entry
        else:
            known = self._full_range(v)
        if kept is None:
            set_entry = None
            range_entry = self.log.derive("Meet", Range(term, new_lo, new_hi), (known, entry))
        else:
            if values is None:
                set_entry = self.log.derive("Filter", InSet(term, kept), (old.set_entry, entry))
            else:
                if has_set:
                    entry = self.log.derive("MeetSet", InSet(term, met), (old.set_entry, entry))
                set_entry = self.log.derive("Filter", InSet(term, kept), (entry, known))
            range_entry = self.log.derive("Hull", Range(term, new_lo, new_hi), (set_entry,))
        tags = list(tags) if old is None else old.tags + tags
        self._store_domain(v, _Domain(new_lo, new_hi, kept, tags, range_entry, set_entry), old)
        return True

    def _store_domain(self, v: Var, new: _Domain, old: _Domain | None) -> None:
        """Make ``new`` v's domain in place of ``old`` (None if v had none), and queue what reads it."""
        self._domains[v] = new
        self._unknown.clear()
        self._cheap_unknown.clear()
        lo, hi = new.lo, new.hi
        if hi <= 1 and (old is None or old.hi > 1):
            self._requeue_premises_of([v])  # newly in [0, 1]: a premise over v may be a group now
        elif old is None and self._use_nowrap_pins:
            self._requeue_premises_of([v])  # newly ranged: a sum over v may not wrap now
        elif lo >= 1 and (old is None or old.lo < 1) and self._in_fork():
            self._requeue_premises_of([v])  # newly nonzero: a factor of a premise may drop now
        elif self._use_integer_bounds or self._use_nonzero_factors:
            # Any narrowing: a sum over v may narrow its other terms (IB), or
            # a factor over v may now be nonzero (NZ).
            self._requeue_premises_of([v])
        if self._waiting:  # rules S and C read domains
            self._wake(self._coi_premise_ids(v), (v,))
        if lo == hi and v not in self._solved:
            self._new_pins.append(v)

    def _substitute_pins(self) -> None:
        """Collapse: replace every variable whose domain has one value v by v (I gives x = v).

        Pin reads x's set {v}; when x has only the range [v, v], Enumerate
        turns it into that set first.
        """
        while self._new_pins:
            v = self._new_pins.pop()
            if v in self._solved:
                continue
            d = self._domains[v]
            value = P.const(d.lo, self.p)
            single = d.set_entry
            if single is None:
                single = self.log.derive(
                    "Enumerate", InSet(self._var_term(v), frozenset((d.lo,))), (d.range_entry,)
                )
            pin = self.log.derive("Pin", EqZero(self._minus(v, value)), (single,))
            self._substitute(v, value, tuple(dict.fromkeys(d.tags)), pin)
            if v in self._pinned_by_constant:
                self.constants_solved += 1
            else:
                self.pinned += 1
    def _open_gates(self) -> bool:
        """Rule GR on each closed gated range to test (_gates_to_test); True if any opened."""
        if not self._gates_to_test:
            return False
        todo, self._gates_to_test = sorted(self._gates_to_test), set()
        opened = False
        for gi in todo:
            if not self._gated[gi].opened:
                opened |= self._rule_gr(gi)
        self._substitute_pins()
        return opened

    def _rule_gr(self, gi: int) -> bool:
        """Rule GR: open gated range gi if its gate is known nonzero; True if it did.

        Uses: the gated range g != 0 => lo <= e <= hi, with g and e as they
        read under the solved equations, and a proof that g is nonzero:
        - g reads as a nonzero constant: NonzeroConst;
        - or the cheap check (rules N, S and NZ: GR runs inside the work
          list, so it starts neither L nor QC; a full check's verdict in
          the cache does not count, _cheap_check) proves g - 1 = 0, and some
          variable y occurs in g - 1 only as c * y, so that g - 1 is
          c * (y - t) with y not in t. Match gives y - t = 0, and Rewrite
          with it turns 1 != 0 (NonzeroConst) into g != 0. With no such y
          the gate stays closed: no rule turns g - 1 = 0 into g != 0, and
          it is not tested again until g reads otherwise.
        Then OpenGate gives lo <= e <= hi.
        Changes the store, by what e reads as:
        - a variable: its domain narrows to [lo, hi] (Narrow);
        - a constant: nothing (the range is true or the premises clash);
        - otherwise e's name r (_name_of) narrows to [lo, hi], by Rewrite
          with r's premise as it reads now; if e has none, a new name
          #gated:<tag> with the premise r - e and the range [lo, hi], by
          Rewrite with its Name leaf.
        Tags: the gated range's, and those of the gate's proof and of the
        solved equations that rewrote the gate.
        Example: m != 0 => v - 1 in [0, 255], with a premise m - 1 = 0,
        gives the new name r with r - (v - 1) = 0 and r in [0, 255]; IB's
        open end then gives v in [1, 256].
        """
        gr = self._gated[gi]
        try:
            g = P.expand(gr.gate, self._plain, self.p, self.max_terms)
        except P.ExpansionLimit:
            return False
        y = one = None
        if P.variables_of(g):
            # As read now: a premise read later over these may prove it.
            for v in P.variables_of(g):
                self._gates_by_var[v].add(gi)
            if self._gates_declined.get(gi) == g:
                return False  # declined for this g: g - 1 still has no such y
            one = P.add(g, P.const(1, self.p), self.p, -1)
            proof = self._cheap_check(P.zkey(one, self.p))
            if not isinstance(proof, Implied):
                return False
            y = self._linear_var(one)
            if y is None:
                if gi not in self._gates_declined:
                    self.gated_ranges_declined += 1
                self._gates_declined[gi] = g
                return False
        elif g:
            proof = Implied("trivial")  # a nonzero constant
        else:
            return False  # g reads 0: the range says nothing
        try:
            e = P.expand(gr.e, self._plain, self.p, self.max_terms)
        except P.ExpansionLimit:
            return False
        gr.opened = True
        for v in [v for v, gis in self._gates_by_var.items() if gi in gis]:
            self._gates_by_var[v].discard(gi)
            if not self._gates_by_var[v]:
                del self._gates_by_var[v]
        self.gated_ranges_opened += 1
        tags = [gr.tag, *proof.premises, *proof.solved, *self._solved_tags_of(gr.gate)]
        tags += self._solved_tags_of(gr.e)
        for n in proof.ranges:
            d = self._domains.get(self._var(n))
            tags += d.tags if d is not None else []
        tags = list(dict.fromkeys(tags))
        values = self._solved_values(gr.vars)

        def opened() -> int:
            # The gate as it reads now, and g != 0: OpenGate gives e in [lo, hi].
            gate = self._gate_reading(gr, values, g, e)
            if y is None:
                nonzero = self._nonzero_const(g[()])
            else:
                nonzero = self._gate_nonzero(proof, one, y)
            return self.log.derive("OpenGate", Range(P.freeze(e), gr.lo, gr.hi), (gate, nonzero))

        vs = P.variables_of(e)
        if not vs:
            return True  # a constant: checked, not stored
        x = min(vs)
        if e == {((x, 1),): 1}:
            self._narrow_domain(x, gr.lo, gr.hi, tags, entry=opened)
            return True
        named = self._name_of(e)
        if named is not None:
            r, i = named

            def moved() -> int:
                fact = Range(self._var_term(r), gr.lo, gr.hi)
                return self._rewrite_chain(opened(), [((r, self._premise_reading(i)), fact)])

            self._narrow_domain(r, gr.lo, gr.hi, tags, entry=moved)
            return True
        # The name's premise is e as written, or as it reads now if the
        # solved equations rewrote it: Rewrite needs the e OpenGate gives.
        e_vars = (self._var(n) for n in variables(gr.e))
        written = gr.e if not self._solved_values(e_vars) else self._poly_expr(e)
        r, named_leaf = self._declare_name(f"#gated:{gr.tag}", written, gr.tag, e)
        fact = Range(self._var_term(r), gr.lo, gr.hi)
        moved_entry = self._rewrite_chain(opened(), [((r, named_leaf), fact)])
        self._store_domain(r, _Domain(gr.lo, gr.hi, None, tags, moved_entry, None), None)
        return True

    @staticmethod
    def _linear_var(a: P.Poly) -> Var | None:
        """The least variable y that occurs in ``a`` only as c * y, or None.

        Then a is c * (y - t) with y not in t.
        """
        linear = {m[0][0] for m in a if len(m) == 1 and m[0][1] == 1}
        for m in a:
            if len(m) > 1 or m and m[0][1] != 1:
                linear.difference_update(v for v, _ in m)
        return min(linear, default=None)

    def _gate_reading(
        self, gr: _Gated, values: tuple[tuple[Var, int, P.Poly], ...], g: P.Poly, e: P.Poly
    ) -> int:
        """The log entry for gated range gr read under ``values``: g != 0 => lo <= e <= hi, expanded.

        ``values`` holds (x, the log entry for x - t = 0, t) for the
        solved variables of gr's gate and expression as written; ``g`` and
        ``e`` are those with the values put in. One Rewrite each, as
        _read_under makes for one polynomial: the j-th concludes the gated
        range with x_1, ..., x_j replaced, written out, and the last with g
        and e. gr's own entry if ``values`` is empty.
        """
        if not values:
            return gr.entry
        upto = [(x, t) for x, _, t in values[:-1]]
        steps = zip(self._written_steps(gr.gate, upto), self._written_steps(gr.e, upto), strict=True)
        facts = [Gated(Written(a), Written(b), gr.lo, gr.hi) for a, b in steps]
        facts.append(Gated(P.freeze(g), P.freeze(e), gr.lo, gr.hi))
        return self._rewrite_chain(gr.entry, zip(((x, eq) for x, eq, _ in values), facts, strict=True))

    def _gate_nonzero(self, proof: Implied, one: P.Poly, y: Var) -> int:
        """The log entry for g != 0, from ``proof``, the cheap check's of g - 1 = 0.

        ``one`` is g - 1, in which y occurs only as c * y: g - 1 is
        c * (y - t), with y not in t. Match turns the proof's key = 0 into
        y - t = 0, and Rewrite with it turns 1 != 0 (NonzeroConst) into
        g != 0: g with t for y is 1. A Hole stands for the key = 0 if the
        proof's rules do not record their steps.
        """
        p = self.p
        k = P.zkey(one, p)
        key_proof = self._proof(proof)
        if key_proof is None:
            key_proof = self._hole(EqZero(k), (*proof.premises, *proof.solved), "_rule_gr")
        inv = pow(one[((y, 1),)], p - 2, p)
        lead = one[k[0][0]]  # g - 1 is lead * k
        eq = self.log.derive("Match", EqZero(P.freeze(P.scale(one, inv, p))), (key_proof,), c=lead * inv % p)
        g = P.add(one, P.const(1, p), p)
        return self.log.derive("Rewrite", NonZero(P.freeze(g)), (eq, self._nonzero_const(1)), x=Variable(y))

    def propagate(self) -> int:
        """Run the store rules (D, O, S', IB, NZ') until nothing changes; return how many pinned.

        It replaces no variable by an equation of rule NZ''s: those wait as
        candidates until add_solved_all (_run_queue).
        """
        before = self.pinned + self.constants_solved
        self._run_queue(propose=False)
        self.propagate_pins.append(self.pinned + self.constants_solved - before)
        return self.propagate_pins[-1]

    def _run_queue(self, propose: bool) -> None:
        """Run the work list until nothing is left.

        Each step runs only when the steps before it have nothing to do:
        1. premises: the store rules on each premise whose reading changed.
           They narrow domains, add nonzero facts, and note rule NZ''s
           candidates; they replace a variable only for a pin;
           then rule GR on the gated ranges those premises may have opened
           (_open_gates); if one opens, step 1 again;
        2. ready equations, lowest index first: the caller's, which have the
           lowest indices; a rejected one waits until a dependency changes.
           Then the NZ' proposal just made (a rejected one leaves the batch);
        3. with ``propose`` (add_solved_all, never propagate): one new
           proposal from rule NZ' (_nz_proposals), lossless ones first.
        After an accepted equation of either kind the loop starts again at
        1: its premises are read first, then any caller equation it woke,
        which so gets its chance before NZ' proposes again. So the caller's
        equations always have the first choice of which variable to replace.

        Every premise is looked at once, then again whenever something it
        depends on changes: one of its variables gets a domain within [0, 1],
        joins a group, or is replaced by its value. Between runs, new
        premises, ranges and their pins queue the premises they change for
        the next one.
        Domains only shrink and a variable is replaced at most once, so the
        premises run out, and then none can give anything new. A premise is
        expanded only if its variables, as it reads now, could fit a rule:
        one variable (D), or all of them within [0, 1] (O); _vars_now says
        when they are read off the key instead.

        Only then is the next equation checked, so each check sees what the
        store rules made of every earlier one.
        """
        todo, self._pending = sorted(self._pending), set()
        self._queue, self._queued = deque(), set()
        try:
            # One-variable premises first: they hold the x^2 - x that O needs.
            self._enqueue(i for i in todo if len(self._premises[i].vars) == 1)
            self._enqueue(todo)
            while True:
                while self._queue:
                    i = self._queue.popleft()
                    self._queued.discard(i)
                    self._propagate_premise(i)
                    self._substitute_pins()
                if self._open_gates():
                    continue  # its premise and range are read first
                # Read candidates lazily. A failed check can take the next one
                # in the same scan. Queued premises require a fresh reading.
                proposals = self._nz_proposals() if propose else iter(())
                while not self._queue:
                    if not self._eq_ready:
                        eq = next(proposals, None)
                        if eq is None:
                            return
                        self._eqs.append(eq)
                        self._ready(len(self._eqs) - 1)
                    j = heapq.heappop(self._eq_ready)
                    self._eq_queued.discard(j)
                    self._check_equation(j)
                    self._substitute_pins()  # rule C's
        finally:
            self._queue = None

    @staticmethod
    def _as_pin(k: P.Key | None) -> tuple[Var, int] | None:
        """(x, value) if the zero key says x = value, else None."""
        if not k:
            return None
        lead, c = k[0]  # monic: the leading term has coefficient 1
        if len(lead) != 1 or lead[0][1] != 1 or c != 1:
            return None
        rest = k[1:]
        if any(m != () for m, _ in rest):
            return None
        value = -rest[0][1] if rest else 0
        return lead[0][0], value

    @property
    def solved_count(self) -> int:
        """Number of solved variables: accepted equations and pins."""
        return len(self._solved)

    def certificate(self, answers: Iterable[tuple[str, Verdict]]) -> dict:
        """The certificate of this run (certificate.py): JSON-ready data.

        ``answers`` are verdicts this solver gave, each with the caller's
        name for it. An Implied whose rules record their steps brings its
        proof, and every log entry the proof rests on, each entry once
        however many answers share it.
        """
        rows = [
            (name, "implied", self.proof_of(v)) if isinstance(v, Implied) else (name, "unknown", None)
            for name, v in answers
        ]
        fresh = self._fresh | set(self._name_leaves.values())  # with the names forks made
        return encode_certificate(self.log, self.table, self.p, rows, fresh, self._inverse_of)

    def make_defs(self, mapping: dict[str, Expr | Opaque | Quotient | Cond]) -> Defs:
        """Validate definitions (D1 fresh, D2 flat, D3 polynomial, quotient, cond or opaque).

        D2: a right-hand side mentions only declared variables, and no
        internal name (add_range_of's, rule RT's, GR's): a query's
        definitions are leaves of its answer's derivation, from which Define
        removes the names' definitions.

        A Cond's guard and branches are checked like any right-hand side (a
        branch may be an expression, a Quotient or a Cond, not Opaque). A
        Quotient(n, d) is stored as the Cond (d, 0, n * inv(d)), its second
        branch Expanded, with inv(d) d's inverse atom (_inverse). If d is a
        constant it is the polynomial n * d^-1 instead, or 0 for d = 0.
        """
        polys, opaque, conds = {}, set(), {}

        def as_written(name: str, rhs: Expr) -> P.Poly | None:
            for n in variables(rhs):  # raises UnsupportedExpr outside the grammar
                v = self._var(n)
                if v not in self.declared:  # also rules out chains
                    raise InvalidDefs(f"D2: {name} := ... mentions undeclared {n}")
                if v in self._fresh:
                    raise InvalidDefs(f"D2: {name} := ... mentions {n}, an internal name, not the caller's")
            # Stored as written: implies applies the solved equations on use,
            # so the Defs stay valid when more equations are solved later.
            try:
                return P.expand(rhs, self._as_written, self.p, self.max_terms)
            except P.ExpansionLimit:
                return None  # queries through the variable report the limit

        def check_branch(name: str, rhs) -> None:
            """A Cond's branch: validated now, expanded when rule I picks it."""
            if isinstance(rhs, Cond):
                as_written(name, rhs.g)
                check_branch(name, rhs.z)
                check_branch(name, rhs.nz)
            elif isinstance(rhs, Quotient):
                as_written(name, rhs.n)
                as_written(name, rhs.d)
            elif isinstance(rhs, Opaque):
                raise InvalidDefs(f"{name} := ... has an opaque branch")
            elif not isinstance(rhs, Expanded):
                as_written(name, rhs)

        for name, rhs in mapping.items():
            v = self._var(name)
            if v in self.declared:
                raise InvalidDefs(f"D1: {name} is declared, it cannot be defined")
            if isinstance(rhs, Opaque):
                opaque.add(v)
            elif isinstance(rhs, Quotient):
                n, d = as_written(name, rhs.n), as_written(name, rhs.d)
                if d is not None and d.keys() <= {()}:
                    # d is a constant: n / d is a polynomial, and 0 for d = 0.
                    c = d.get((), 0)
                    if not c:
                        polys[v] = {}
                    else:
                        inv = pow(c, self.p - 2, self.p)
                        polys[v] = None if n is None else P.scale(n, inv, self.p)
                else:
                    conds[v] = (d, 0, Expanded(self._over(n, d)))
            elif isinstance(rhs, Cond):
                check_branch(name, rhs.z)
                check_branch(name, rhs.nz)
                conds[v] = (as_written(name, rhs.g), rhs.z, rhs.nz)
            elif isinstance(rhs, Expanded):  # a branch rule I picked
                polys[v] = rhs.poly
            else:
                polys[v] = as_written(name, rhs)
        return Defs(polys, frozenset(opaque), id(self.table), conds)

    def _over(self, n: P.Poly | None, d: P.Poly | None) -> P.Poly | None:
        """n * inv(d), with inv(d) d's inverse atom; None if n or d is too big, or it is."""
        if n is None or d is None:
            return None
        try:
            return P.mul(n, self._inverse(d), self.p, self.max_terms)
        except P.ExpansionLimit:
            return None

    def extend_defs(
        self, defs: Defs, name: str, rhs: Expr | Opaque | Quotient | Cond
    ) -> Defs:
        """``defs`` with ``name := rhs`` added (or replaced), validated like make_defs.

        Only the new right-hand side is expanded, so a caller trying several
        values for one variable does not pay for the rest each time.
        """
        one = self.make_defs({name: rhs})
        if defs is NO_DEFS:
            return one
        if defs.owner != id(self.table):
            raise ValueError("defs were made by a solver with another table")
        v = self._var(name)
        polys = {x: t for x, t in defs.polys.items() if x != v}
        polys.update(one.polys)
        conds = {x: t for x, t in defs.conds.items() if x != v}
        conds.update(one.conds)
        return Defs(polys, (defs.opaque - {v}) | one.opaque, defs.owner, conds)

    # ------------------------------------------------------------ query

    def implies(self, q: Expr, defs: Defs = NO_DEFS) -> Verdict:
        """Is ``q = 0`` implied? ``q`` itself is never modified.

        q mentions declared variables and the variables ``defs`` defines;
        an undeclared one it does not define, or an internal name, is a
        caller error (UndefinedVariable).
        """
        if defs is not NO_DEFS and defs.owner != id(self.table):
            raise ValueError("defs were made by a solver with another table")
        names = variables(q)
        # Sort q's non-declared variables into defined (used), conditional
        # (a quotient among them) and opaque ones; anything else is a caller
        # error.
        used, opaque, conds = [], [], []
        for n in sorted(names):
            v = self._var(n)
            if v in self._fresh:
                raise UndefinedVariable(_internal(n))
            if v in self.declared:
                continue
            if not defs.defines(v):
                raise UndefinedVariable(f"{n} is neither declared nor defined")
            if v in defs.opaque:
                opaque.append(n)
            elif v in defs.conds:
                conds.append(n)
            else:
                used.append(n)
        if opaque:
            return Unknown(f"opaque: {', '.join(opaque)}", "opaque")
        if conds:
            return self._rule_i(Zero(q), defs, conds)

        try:
            a = P.expand(q, self._expander(defs), self.p, self.max_terms)
        except P.ExpansionLimit:
            return Unknown("expansion limit", "expansion-limit")
        if self._inverse_of and not P.variables_of(a).isdisjoint(self._inverse_of):
            return self._rule_u(q, a, used, names, defs)
        k = P.zkey(a, self.p)
        verdict = self._decide_full(k, q, defs)
        if isinstance(verdict, Implied):
            # The cached verdict is shared; report this query's own definitions
            # and the solved equations that rewrote q (directly or via a Def).
            qvars = self._q_vars(names, defs)
            mine = self._solved_tags(qvars)
            solved = tuple(sorted(set(verdict.solved) | set(mine)))
            proof = verdict.proof
            if proof is not None:
                proof = self._goal_proof(proof, q, a, k, qvars, used, defs)
            return Implied(
                verdict.rule, verdict.premises, verdict.ranges, tuple(used), solved, proof=proof
            )
        return verdict

    def implies_equal(self, a: Expr, b: Expr, defs: Defs = NO_DEFS) -> Verdict:
        """Is ``a = b`` implied, as values in F_p? The same question as implies(a - b)."""
        return self.implies([a, "-", b], defs)

    def bounded(self, e: Expr, hi: int, defs: Defs = NO_DEFS) -> Verdict:
        """Is ``0 <= e <= hi`` implied, for e's representative? Decided by ``interval``.

        If ``e`` mentions a conditional definition, rule I splits first.
        An internal name in e is a caller error, as in implies.
        Its proof (pending, _bounded_entry): Interval of e read under the
        definitions and the solved equations, Reduce with j = 0, the
        Rewrites back to e as asked, and Weaken to [0, hi].
        """
        names = variables(e)
        self._no_internal_names(names)
        conds = self._cond_names(names, defs)
        if conds:
            return self._rule_i(Bounded(e, hi), defs, conds)
        nf = self.normal_form(e, defs)
        iv = None if nf is None else self._interval_of(dict(nf))
        if iv is None:
            return Unknown("interval: not affine over ranged variables", "no-interval")
        _, top, used = iv
        if top > hi:
            return Unknown(f"interval: up to {top}, bound {hi}", "interval-bound")
        # interval read e, so every name in it is declared or defined.
        mine = tuple(sorted(n for n in names if self._var(n) not in self.declared))
        qvars = self._q_vars(names, defs)
        solved = self._solved_tags(qvars)
        ranged = tuple(self.table.name(v) for v in used)
        domains = {v: self._domains[v] for v in used}
        proof = _LazyProof(self._bounded_entry, e, dict(nf), hi, domains, mine, defs, self._solved_list(qvars))
        return Implied("interval", ranges=ranged, defs=mine, solved=solved, proof=proof)

    def _bounded_entry(
        self,
        e: Expr,
        a: P.Poly,
        hi: int,
        domains: Mapping[Var, _Domain],
        used: Iterable[str],
        defs: Defs,
        solved: list[tuple[Var, int, P.Poly]],
    ) -> int:
        """The proof of 0 <= e <= hi (bounded): e's expansion ``a`` has an integer range within [0, p).

        ``domains`` holds the ranges of a's variables that the interval
        read; ``used`` names e's defined variables, and ``solved`` holds
        (x, the log entry for x - t = 0, t) for each solved variable e
        reaches, as they were when e was answered. Interval gives
        L <= N(a) <= H, and Reduce with j = 0 the range [L, H] of a; the
        Rewrites by e's definitions and solved equations write it back to
        e as asked (_written_back), and Weaken widens it to [0, hi] (and
        takes it to e as asked, if nothing rewrote e).
        """
        at, lo, top = self._interval_entry(a, domains)
        at = self.log.derive("Reduce", Range(P.freeze(a), lo, top), (at,), j=0)
        defined = [self._var(n) for n in used]
        if defined or solved:
            at = self._written_back(at, e, defined, defs, solved, lambda w: Range(w, lo, top))
        goal = Range(Written.of(e), 0, hi)
        if self.log[at].fact == goal:
            return at
        return self.log.derive("Weaken", goal, (at,))

    def entails(self, goals: Iterable[Goal], defs: Defs = NO_DEFS) -> Verdict:
        """Is every goal implied? One verdict for the conjunction.

        A Zero goal is decided by ``implies``, a Bounded one by ``bounded``,
        an AnyOf by its options (_any_of). Implied rests on everything the
        goals' verdicts rest on (a single goal's verdict is returned as it
        is; no goals is "trivial"); Unknown is the first goal that is not
        implied, with its kind. The proof of several goals (or none) is of
        AnyOf with one option, the goals' facts: AnyOf from each goal's
        proof.
        """
        goals = tuple(goals)
        parts = self._entail_each(goals, defs)
        if isinstance(parts, Unknown):
            return parts
        if len(parts) == 1:
            return parts[0]
        return self._conjunction(parts, proof=_LazyProof(self._any_of_entry, (("", goals),), 0, parts))

    def _entail_each(self, goals: tuple[Goal, ...], defs: Defs) -> list[Implied] | Unknown:
        """Each goal's verdict, in order; Unknown for the first goal that is not implied, with its kind."""
        parts: list[Implied] = []
        for i, g in enumerate(goals):
            v = self._entail_one(g, defs)
            if isinstance(v, Unknown):
                return Unknown(f"goal {i} {g}: {v.note}", v.kind)
            parts.append(v)
        return parts

    def _conjunction(self, parts: list[Implied], **fields) -> Implied:
        """One verdict resting on everything the goals' verdicts ``parts`` rest on (one goal's is its own), with ``fields`` set."""
        if len(parts) == 1:
            return replace(parts[0], **fields)
        merged = self._merged("conjunction" if parts else "trivial", parts)
        return replace(merged, defs=tuple(sorted({n for v in parts for n in v.defs})), **fields)

    def _any_of_entry(self, options: tuple[tuple[str, tuple[Goal, ...]], ...], i: int, parts: list[Implied]) -> int:
        """The proof of AnyOf over ``options`` (each a label and its goals) by AnyOf from option ``i``.

        ``parts`` are the verdicts on option i's goals, in order. A Hole
        stands for a goal whose verdict has no proof.
        """
        fact = AnyOfFact(tuple(tuple(_goal_fact(g) for g in goals) for _, goals in options))
        premises = [self._proof_or_hole(v, f, "_any_of") for v, f in zip(parts, fact.options[i], strict=True)]
        return self.log.derive("AnyOf", fact, premises, i=i)

    def _no_internal_names(self, names: set[str]) -> None:
        """Raise UndefinedVariable if ``names`` holds an internal name: a goal never mentions one."""
        if not self._fresh_names.isdisjoint(names):
            raise UndefinedVariable(_internal(min(self._fresh_names & names)))

    def _entail_one(self, g: Goal, defs: Defs) -> Verdict:
        """One goal: Zero by implies, Bounded by bounded, AnyOf by its options."""
        if isinstance(g, Zero):
            return self.implies(g.e, defs)
        if isinstance(g, Bounded):
            return self.bounded(g.e, g.hi, defs)
        if isinstance(g, AnyOf):
            return self._any_of(g, defs)
        raise TypeError(f"not a goal: {g!r}")

    def _any_of(self, g: AnyOf, defs: Defs) -> Verdict:
        """Some option's goals all hold: the first option entailed, in order.

        If any option mentions a conditional definition, rule I splits the
        whole goal first, so the options are tried in each case separately
        (one may hold in one case and another in the next). Implied carries
        the label of the option that held in ``chosen``. Its proof (pending,
        _any_of_entry): AnyOf from the proofs of that option's goals.
        """
        names = _goal_names(g)
        self._no_internal_names(names)
        conds = self._cond_names(names, defs)
        if conds:
            return self._rule_i(g, defs, conds)
        notes, kind = [], None
        for i, (label, goals) in enumerate(g.options):
            parts = self._entail_each(goals, defs)
            if not isinstance(parts, Unknown):
                proof = _LazyProof(self._any_of_entry, g.options, i, parts)
                return self._conjunction(parts, chosen=(label,), proof=proof)
            notes.append(f"{label}: {parts.note}")
            kind = kind or parts.kind
        return Unknown("no option holds: " + "; ".join(notes), kind or "no-match")

    def _cond_names(self, names: Iterable[str], defs: Defs) -> list[str]:
        """The names among ``names`` that ``defs`` defines by a Cond, sorted."""
        if not defs.conds:
            return []
        out = []
        for n in names:
            try:
                v = self._var(n)
            except UndefinedVariable:
                continue  # the caller's check reports it
            if v in defs.conds:
                out.append(n)
        return sorted(out)

    def normal_form(
        self, e: Expr, defs: Defs = NO_DEFS, free: Iterable[str] = ()
    ) -> tuple | None:
        """``e`` expanded under the Defs and the solved equations, as a hashable value.

        For proposing candidates only (e.g. an index of lookups): two expressions
        with the same normal form are equal, but a caller that relies on it must
        still ask implies or implies_equal, so that every verdict comes from the
        rules. Names in ``free`` stay plain variables (e.g. the unknowns of a
        witness search). None if ``e`` mentions an opaque or unknown variable,
        or is too big.
        """
        free = set(free)
        for n in variables(e):
            if n in free:
                continue  # no value of its own: expands to itself
            try:
                v = self._var(n)
            except UndefinedVariable:
                return None
            if not (v in self.declared or v in defs.polys):
                return None
        try:
            return tuple(sorted(P.expand(e, self._expander(defs), self.p, self.max_terms).items()))
        except P.ExpansionLimit:
            return None

    def linear_root(self, e: Expr, x: str, defs: Defs = NO_DEFS) -> int | None:
        """The value of ``x`` that makes ``e`` zero, if ``e`` reads a*x + c with a != 0.

        ``e`` is read under the Defs and the solved equations, with ``x`` a
        plain variable; a and c must be constants. For proposing candidates
        only, like normal_form: a caller that uses the value must still have
        it checked.
        """
        nf = self.normal_form(e, defs, free=[x])
        if nf is None:
            return None
        lin = ((self._var(x), 1),)
        a = c = 0
        for m, k in nf:
            if m == ():
                c = k
            elif m == lin:
                a = k
            else:
                return None
        if not a:
            return None
        return -c * pow(a, self.p - 2, self.p) % self.p

    def interval(
        self, e: Expr, defs: Defs = NO_DEFS
    ) -> tuple[int, int, tuple[str, ...]] | None:
        """(lo, hi, ranged variables) with 0 <= lo <= e's representative <= hi < p, or None.

        ``e`` is read under the Defs and the solved equations. It must then be
        affine, c + sum w_i * x_i, with every x_i ranged. Reading each w_i and
        c as a signed integer, the integer sum lies in [lo, hi]; if that is
        within [0, p), the sum does not wrap, so it is e's representative.
        """
        nf = self.normal_form(e, defs)
        if nf is None:
            return None
        iv = self._interval_of(dict(nf))
        if iv is None:
            return None
        lo, hi, used = iv
        return lo, hi, tuple(self.table.name(v) for v in used)

    def _interval_of(self, a: P.Poly) -> tuple[int, int, list[Var]] | None:
        """(lo, hi, ranged variables) for the expanded polynomial ``a``, as in ``interval``."""
        p = self.p

        def signed(c: int) -> int:
            return c - p if c > p // 2 else c

        lo = hi = 0
        used = []
        for m, k in a.items():
            k = signed(k)
            if m == ():
                lo += k
                hi += k
                continue
            if len(m) != 1 or m[0][1] != 1:
                return None  # not affine
            v = m[0][0]
            d = self._domains.get(v)
            if d is None:
                return None
            lo += k * (d.lo if k > 0 else d.hi)
            hi += k * (d.hi if k > 0 else d.lo)
            used.append(v)
        if lo < 0 or hi >= p:
            return None
        return lo, hi, used

    def premises_mentioning(self, name: str) -> list[Expr]:
        """The premises, as written, that mention the variable ``name``.

        For a caller that looks for a shape in the written form (e.g. the
        witness search reading f * (x_1' + ... + x_n') + c); not expanded.
        """
        return [self._premises[i].expr for i in self._by_var.get(self._var(name), [])]

    def _expander(self, defs: Defs):
        """Expansion lookup: Defs (reduced on use), then the solved equations."""

        def lookup(n: str) -> P.Poly:
            v = self._var(n)
            if v in defs.polys:
                if defs.polys[v] is None:
                    raise P.ExpansionLimit
                return self._apply_solved(defs.polys[v])
            return self._plain(n)

        return lookup

    def _q_vars(self, names: set[str], defs: Defs) -> set[Var]:
        """Declared variables of q, including those inside the Defs it uses."""
        out = set()
        for n in names:
            v = self._var(n)
            if v in self.declared:
                out.add(v)
            elif defs.polys.get(v):
                out |= P.variables_of(defs.polys[v])
        return out

    def _decide_cached(self, k: P.Key) -> Verdict:
        """The cheap check of k: rules N, S and NZ, through the verdict cache.

        For a key a rule asks about while it works (the parts of rule L,
        rule I's guards, the nonzero index, the cases of rule QC), so that
        it starts neither L nor QC itself. A cached
        Unknown came from the full check, so the cheap rules fail on k too.
        Only an Implied is stored: a cheap Unknown stored under k would stop
        a later full check of k from trying L and QC.
        """
        verdict = self._implied.get(k) or self._unknown.get(k)
        if verdict is None:
            verdict = self._decide(k)
            if isinstance(verdict, Implied):
                self._implied[k] = verdict
        return verdict

    def _cheap_check(self, k: P.Key) -> Verdict:
        """The cheap check of k (rules N, S and NZ) alone: _decide_cached, unless that holds the full check's Implied.

        The verdict cache serves both checks, so an Implied there may come
        from rule L or QC; then rules N, S and NZ are tried, once until the
        store changes (an Implied for good), and their verdict is cached
        apart.
        """
        verdict = self._decide_cached(k)
        if isinstance(verdict, Implied) and verdict.rule in _FULL_CHECK_RULES:
            verdict = self._cheap_implied.get(k) or self._cheap_unknown.get(k)
            if verdict is None:
                verdict = self._decide(k)
                if isinstance(verdict, Implied):
                    self._cheap_implied[k] = verdict
                else:
                    self._cheap_unknown[k] = verdict
        return verdict

    def _proof_or_hole(self, verdict: Implied, fact: Fact, site: str) -> int:
        """The log entry for ``verdict``'s proof, whose fact is ``fact``; a Hole named after ``site`` if it has none."""
        entry = self._proof(verdict)
        if entry is not None:
            return entry
        return self.log.hole(fact, site, (*verdict.premises, *verdict.solved))

    def _decide_full(self, k: P.Key, q: Expr | None = None, defs: Defs = NO_DEFS) -> Verdict:
        """The full check of k: rules N, S and NZ, then L on q as written (if given), then QC.

        Queries with the same key are the same question, answered once: an
        Implied (from either check) and the Unknown of a full check are
        cached. Rule L is the exception. It reads q as written, not k, so
        it is tried on q even when k's Unknown is cached; if it holds, its
        verdict is about q's zeros, so it serves every query with key k.
        """
        verdict = self._implied.get(k)
        if verdict is not None:
            return verdict
        known = self._unknown.get(k)
        verdict = known if known is not None else self._decide(k)
        if isinstance(verdict, Unknown) and q is not None:
            by_sum = self._rule_l(q, defs)
            if isinstance(by_sum, Implied):
                verdict = by_sum
        if isinstance(verdict, Unknown) and known is None and self._use_query_split:
            by_cases = self._rule_qc(k)
            if by_cases is not None:
                verdict = by_cases
        if isinstance(verdict, Implied):
            self._implied[k] = verdict
        elif known is None:
            self._unknown[k] = verdict
        return verdict

    def _decide(self, k: P.Key) -> Verdict:
        """Try the rules in order, cheapest first; the first Implied wins."""
        declined = []
        rules = (self._rule_n, self._rule_s)
        if self._use_nonzero_factors:
            rules += (self._rule_nz,)
        for rule in rules:
            v = rule(k)
            if isinstance(v, Implied):
                return v
            declined.append(v)
        # Report the most specific reason any rule gave.
        kind = next((v.kind for v in declined if v.kind != "no-match"), "no-match")
        return Unknown("; ".join(v.note for v in declined), kind)

    # ------------------------------------------------------------ rule N

    def _rule_n(self, k: P.Key) -> Verdict:
        """Rule N: q has the same zero key as some premise."""
        if k == P.ZERO:
            return Implied("trivial", proof=self._zero_proof())
        if P.is_constant(k):
            return Unknown("N: nonzero constant", "nonzero-constant")
        # A premise with key k mentions every variable of k, directly or through
        # a solved value (_coi_premise_ids): looking up one of them is enough.
        # Pick the rarest one, so we expand as few premises as possible.
        v = min(P.key_vars(k), key=lambda x: len(self._coi_premise_ids(x)))
        for i in self._coi_premise_ids(v):
            if self._premise_key(i) == k:
                prem = self._premises[i]
                return Implied(
                    "normalize",
                    (prem.tag, *prem.basis),
                    solved=self._solved_tags_of(prem.expr),
                    proof=self._key_proof(i),
                )
        return Unknown("N: no premise with this normal form")

    def _coi_premise_ids(self, v: Var) -> list[int]:
        """Premises whose key (under the solved equations) can mention v.

        Expansion only removes variables, so such a premise mentions v as
        written, or mentions a solved y whose value mentions v. Solved values
        are fully reduced, so one level of _occurs_in is enough.
        """
        ids = self._by_var.get(v, [])
        via = self._occurs_in.get(v)
        if not via:
            return ids
        out = set(ids)
        for y in via:
            out.update(self._by_var.get(y, ()))
        return sorted(out)

    def _drop_stale(self, prem: _Premise) -> _Premise:
        """Drop the premise's derived data if solved equations changed since."""
        if prem.version != self._solved_version:
            prem.version = self._solved_version
            prem.key, prem.expanded, prem.kvars = None, False, None
            prem.lead, prem.reading, prem.key_proof = 0, None, None
            prem.polys, prem.sums, prem.kept = {}, None, {}
        return prem

    def _premise_key(self, i: int) -> P.Key | None:
        """The premise's zero key, expanded on first use and then cached."""
        prem = self._drop_stale(self._premises[i])
        if not prem.expanded:
            prem.expanded = True
            self.premises_expanded += 1
            try:
                a = P.expand(prem.expr, self._plain, self.p, self.max_terms)
                prem.key = P.zkey(a, self.p)
                prem.lead = a[prem.key[0][0]] if a else 0  # the key's first term is a's leading one
            except P.ExpansionLimit:
                prem.key = None  # too big: this premise never matches
        return prem.key

    def _premise_reading(self, i: int) -> int:
        """The log entry for premise i as it reads now: e = 0 under the solved equations.

        The premise's own entry if none of its variables is solved (its
        written form expands to the reading); else a chain of Rewrites from
        it, one for each solved variable x_j it mentions: the j-th step
        concludes e with x_1, ..., x_j replaced by their values, written
        out, and the last the reading, expanded. For a premise whose key is
        computed; cached until the solved equations change.
        """
        prem = self._drop_stale(self._premises[i])
        if prem.reading is None:
            values = self._solved_values(prem.vars)
            if not values:
                prem.reading = prem.entry
            else:
                k = self._premise_key(i)
                fact = EqZero(tuple((m, c * prem.lead % self.p) for m, c in k))
                prem.reading = self._read_under(prem.entry, prem.expr, values, last=fact)
        return prem.reading

    def _premise_now(self, i: int) -> tuple[int, Expr, tuple[tuple[Var, int, P.Poly], ...]]:
        """Premise i's entry, its expression as written and its solved values now: _read_under's arguments.

        For a proof made later than the reading it is of: the reading as
        written, its solved variables' values put in, never expanded.
        """
        prem = self._premises[i]
        return prem.entry, prem.expr, self._solved_values(prem.vars)

    def _key_proof(self, i: int) -> int:
        """The log entry for premise i's key = 0: Match from its reading (the reading is lead * key).

        Cached until the solved equations change, as the reading is.
        """
        prem = self._drop_stale(self._premises[i])
        if prem.key_proof is None:
            reading = self._premise_reading(i)
            if prem.lead == 1 and self.log[reading].rule != "Input":
                prem.key_proof = reading  # the reading is the key itself
            else:
                c = pow(prem.lead, self.p - 2, self.p)
                prem.key_proof = self.log.derive("Match", EqZero(prem.key), (reading,), c=c)
        return prem.key_proof

    def _zero_proof(self) -> int:
        """The log entry for 0 = 0 (rule Zero), made once."""
        if self._zero_entry is None:
            self._zero_entry = self.log.derive("Zero", EqZero(P.ZERO))
        return self._zero_entry

    def _match_key(self, proof: int, k: P.Key, lead: int) -> int:
        """From ``proof``, of k = 0, the log entry for lead * k = 0 (a polynomial whose key is k)."""
        if lead in (0, 1):
            return proof  # k is the zero key (0 = 0), or the polynomial is k itself
        fact = EqZero(tuple((m, c * lead % self.p) for m, c in k))
        return self.log.derive("Match", fact, (proof,), c=lead)

    def _def_entry(self, defs: Defs, f: Var) -> int:
        """The log entry for f's definition in ``defs``: f - t = 0 for a polynomial t, or the Case.

        Where rule I resolved f (_Resolved), CaseZero or CaseNonzero from
        f's definition before; else the Def leaf for the query's own
        definition, made once per Defs. A Case with a branch too big to
        write gets a Hole instead, which only rule I reads (_case_entry, which
        then makes a Hole of its own).
        """
        while isinstance(defs, _Resolved):
            made = defs.derived.get(f)
            if made is not None:
                return self._forced(made)
            defs = defs.source
        held = self._def_entries.get(id(defs))
        if held is None or held[0] is not defs:
            held = self._def_entries[id(defs)] = (defs, {})
        entry = held[1].get(f)
        if entry is None:
            fact = self._def_fact(defs, f)
            if fact is None:
                entry = self.log.hole(EqZero(self._var_term(f)), "_rule_i", (self.table.name(f),))
            else:
                entry = self.log.leaf("Def", fact, tag=self.table.name(f))
            held[1][f] = entry
        return entry

    def _def_fact(self, defs: Defs, f: Var) -> Fact | None:
        """f's definition in ``defs`` as a fact: f - t = 0, or f := (c = 0 ? a : b); None if too big."""
        rhs = self._definition(defs, f)
        if rhs is None:
            return None
        if isinstance(rhs, Case):
            return CaseDef(f, rhs.c, rhs.a, rhs.b)
        return EqZero(self._minus(f, dict(rhs)))

    def _definition(self, defs: Defs, f: Var) -> tuple | Case | None:
        """f's right-hand side in ``defs``, frozen, as written: a polynomial or a Case; None if too big.

        A Case's branches are read as make_defs reads a right-hand side: a
        Quotient(n, d) is the Case (d, 0, n * inv(d)), or a polynomial if d
        is a constant.
        """
        if f in defs.polys:
            t = defs.polys[f]
            return None if t is None else P.freeze(t)
        g, z, nz = defs.conds[f]
        if g is None:
            return None
        name = self.table.name(f)
        a = self._definition(self.make_defs({name: z}), f)
        b = self._definition(self.make_defs({name: nz}), f)
        return None if a is None or b is None else Case(P.freeze(g), a, b)

    def _goal_proof(
        self, proof: int, q: Expr, a: P.Poly, k: P.Key, qvars: set[Var], used: list[str], defs: Defs
    ) -> _PendingProof:
        """From ``proof``, of the key of q's expansion a, the proof of q = 0 as asked: pending.

        q expands to a by the query's definitions and the solved equations
        of the variables it reaches: after Match to a = 0, one Rewrite by
        each of those. With neither, q itself expands to a: one Match (or
        Zero, for a = 0). Most answers are never certified, so the entries
        are made only when proof_of asks; the equations' entries and values
        are taken now, as later ones may rewrite them.
        """
        lead = a[k[0][0]] if a else 0  # a is lead * k: a itself need not be kept
        return _PendingProof(self, proof, q, k, lead, used, defs, self._solved_list(qvars))

    def _written_back(
        self,
        at: int,
        q: Expr,
        defined: list[Var],
        defs: Defs,
        solved: Iterable[tuple[Var, int, P.Poly]],
        kind: Callable[[Term], Fact],
    ) -> int:
        """From ``at``, of the fact ``kind`` of q's expansion, the log entry for ``kind`` of q as asked.

        q expands by the definitions of ``defined`` in ``defs`` (f - t = 0,
        t as the definition writes it, which may mention solved variables),
        then by ``solved``, which holds (x, the log entry for x - t = 0, t)
        for each solved variable q reaches. One Rewrite by each undoes
        that, the last put in first: the j-th fact back has x_1, ..., x_j
        replaced, written out.
        """
        eqs = [(f, self._def_entry(defs, f), defs.polys[f]) for f in defined]
        eqs += sorted(solved, key=lambda e: e[0])
        between = self._written_steps(q, [(x, t) for x, _, t in eqs[:-1]])
        facts = [kind(Written.of(q)), *(kind(Written(e)) for e in between)]
        steps = [((x, eq), facts[j]) for j, (x, eq, _) in reversed(list(enumerate(eqs)))]
        return self._rewrite_chain(at, steps)

    def _solved_list(self, vs: Iterable[Var]) -> list[tuple[Var, int, P.Poly]]:
        """(x, the log entry for x - t = 0, t) for each solved x among ``vs``: what a goal over them was read under."""
        return [(v, self._solved_entry[v], self._solved[v]) for v in vs if v in self._solved]

    def proof_of(self, verdict: Verdict) -> int | None:
        """The log entry for a verdict's goal, made now if it is pending; None for no proof.

        An answer's derivation rests on the caller's facts and the query's
        definitions, not on internal names: Define discharges the Name leaf
        of each name its proof reaches (_defined). The rules that read a
        verdict's proof inside another take it as made (_proof).
        """
        root = self._proof(verdict)
        return None if root is None else self._defined(root)

    def _proof(self, verdict: Verdict) -> int | None:
        """The log entry for a verdict's goal as its rules made it (made now if pending); None for no proof."""
        return self._forced(getattr(verdict, "proof", None))

    def _defined(self, root: int) -> int:
        """``root``, under one Define for each internal name whose Name leaf it rests on, the newest first.

        Define, from Gamma, r - e = 0 |- phi, gives Gamma |- phi when r is
        not in e, nor in any other leaf left, nor in phi. A name's
        definition mentions only names made before it, so once the newer
        ones are discharged, an older r is in its own leaf only. A name for
        which the side condition fails (phi, or a leaf such as an
        assumption, mentions it) stays a leaf, and so may the older names
        its definition mentions. Its data: "r", and "discharges", the Name
        leaf. Made once per root.
        """
        made = self._defined_roots.get(root)
        if made is not None:
            return made
        log = self.log
        fact = log[root].fact
        left = set(log.leaves(root))
        at = root
        for leaf in sorted((j for j in left if log[j].rule == "Name"), reverse=True):
            r = self._name_leaves.get(leaf)
            if r is None or not self._may_define(r, leaf, fact, left):
                continue
            at = log.derive("Define", fact, (at,), r=Variable(r), discharges=[leaf])
            left.discard(leaf)
        self._defined_roots[root] = at
        return at

    def _may_define(self, r: Var, leaf: int, fact: Fact, left: Iterable[int]) -> bool:
        """Define's side condition: the Name leaf ``leaf`` is r - e = 0 with r not in e, and r is in no other leaf of ``left`` nor in ``fact``."""
        name = self.table.name(r)
        e = self.log[leaf].fact
        if not isinstance(e, EqZero):
            return False
        if isinstance(e.e, Written):
            x = e.e.expr
            if not (isinstance(x, list) and len(x) == 3 and x[:2] == [name, "-"] and name not in variables(x[2])):
                return False
        else:
            poly = dict(e.e)
            if poly.get(((r, 1),)) != 1 or any(v == r for m in poly if m != ((r, 1),) for v, _ in m):
                return False
        if name in self._names_of(fact):
            return False
        return not any(name in self._leaf_names(j) for j in left if j != leaf)

    def _leaf_names(self, leaf: int) -> frozenset[str]:
        """The variable names leaf ``leaf``'s fact mentions; kept, as leaves never change."""
        names = self._names_in_leaf.get(leaf)
        if names is None:
            names = self._names_in_leaf[leaf] = self._names_of(self.log[leaf].fact)
        return names

    def _names_of(self, fact: object) -> frozenset[str]:
        """The variable names a fact mentions, written or expanded (a polynomial, a Case's branch, an AnyOf's options)."""
        if isinstance(fact, Written):
            return frozenset(variables(fact.expr))
        if isinstance(fact, tuple):  # a frozen polynomial
            return frozenset(self.table.name(v) for m, _ in fact for v, _ in m)
        if isinstance(fact, (EqZero, NonZero, Range, InSet, IntRange)):
            return self._names_of(fact.e)
        if isinstance(fact, Gated):
            return self._names_of(fact.g) | self._names_of(fact.e)
        if isinstance(fact, OneHot):
            return frozenset(self.table.name(v) for v in fact.xs)
        if isinstance(fact, AnyOfFact):
            return frozenset().union(*(self._names_of(g) for o in fact.options for g in o))
        if isinstance(fact, (Case, CaseDef)):
            out = self._names_of(fact.c) | self._names_of(fact.a) | self._names_of(fact.b)
            return out | {self.table.name(fact.f)} if isinstance(fact, CaseDef) else out
        return frozenset()  # bottom

    @staticmethod
    def _forced(proof: object) -> int | None:
        """A proof as a log entry: an entry, or a pending one (_PendingProof, _LazyProof) made now."""
        return proof() if callable(proof) else proof

    def _vars_from_key(self, i: int) -> set[Var]:
        """The variables of the premise's key; empty if it has none or is too big."""
        prem = self._drop_stale(self._premises[i])
        if prem.kvars is None:
            k = self._premise_key(i)
            prem.kvars = P.key_vars(k) if k else set()
        return prem.kvars

    def _premise_factors(self, i: int) -> list:
        """The premise's top-level factors as written, computed once."""
        prem = self._premises[i]
        if prem.factors is None:
            prem.factors = product_factors(prem.expr)
            prem.factor_vars = [
                {self._var(n) for n in variables(f)} for f in prem.factors
            ]
            prem.written_vars = set().union(*prem.factor_vars)
        return prem.factors

    # ------------------------------------------------------------ rule S

    def _premise_sums(self, i: int) -> list:
        """The premise's top-level factors that read as a sum of non-negative terms.

        Each is (factor position, {a_i: c_i}, squares): the factor is
        sum c_i * a_i + sum c_j * L_j^2 with L_j affine (_nonneg_terms), and
        has two terms or more, or a square. Computed on first use and cached,
        so only premises that rule S actually looks at are ever split. Each
        factor is fully expanded, so a factor that becomes a sum only after
        cancellation (x*y - x*y + a + b) is still found.
        """
        prem = self._drop_stale(self._premises[i])
        if prem.sums is None:
            self.premises_split += 1
            self._premise_factors(i)
            prem.sums = []
            for fi in range(len(prem.factors)):
                # Expansion never adds variables, so fewer than 2 means never a sum.
                if len(prem.factor_vars[fi]) < 2:
                    continue
                poly = self._factor_poly(prem, fi)
                terms = self._nonneg_terms(poly) if poly else None
                if terms is not None and (terms[1] or len(terms[0]) >= 2):
                    prem.sums.append((fi, *terms))
        return prem.sums

    def _factor_poly(self, prem: _Premise, fi: int) -> P.Poly | None:
        """Expansion of one factor, cached; None if it is too big."""
        if fi not in prem.polys:
            try:
                prem.polys[fi] = P.expand(
                    prem.factors[fi], self._plain, self.p, self.max_terms
                )
            except P.ExpansionLimit:
                prem.polys[fi] = None
        return prem.polys[fi]

    def _rule_s(self, k: P.Key) -> Verdict:
        """Rule S: q is G * T, where some premise is G * (a sum with the term T).

        The sum reads sum c_i * a_i + sum c_j * L_j^2 over ranged variables,
        and T is an a_i or an L_j. If the integer value of the sum cannot
        reach p (_no_wrap_terms), then in a model with G != 0 the sum is 0
        mod p, hence 0, hence every term is 0: a_i = 0 and L_j = 0. In a
        model with G = 0, G * T is 0 anyway. Only ranged variables of q can
        occur in T. Its proof (pending, _no_wrap_entry): NoWrap, after
        Match if the sum is scaled for the bound, then Match to q's key.
        """
        notes, kind = [], "no-match"
        for a in sorted(P.key_vars(k)):
            if a not in self._domains:  # an unranged a can never pass the bound
                continue
            # A premise whose sum contains a mentions a, directly or through a
            # solved value, so _coi_premise_ids finds every candidate (as in rule N).
            for idx in self._coi_premise_ids(a):
                sums = self._premise_sums(idx)
                prem = self._premises[idx]
                for fi, linear, squares in sums:
                    term = self._term_with(a, linear, squares)
                    if term is None:
                        continue
                    g = self._other_factors_times(prem, fi, term)
                    # The shape must match q (up to a constant factor) first.
                    if g is None or P.zkey(g, self.p) != k:
                        continue
                    # The shape matches; only the no-wrap condition is left.
                    why = self._no_wrap_terms(linear, squares)
                    if why:
                        kind, msg = why
                        notes.append(f"{prem.tag}: {msg}")
                        continue
                    # Report every variable of the sum: all their ranges were used.
                    sum_vars = self._term_vars(linear, squares)
                    ranged = sorted(self.table.name(v) for v in sum_vars)
                    polys = [self._factor_poly(prem, j) for j in range(len(prem.factors))]
                    domains = {v: self._domains[v] for v in sum_vars}
                    proof = _LazyProof(
                        self._no_wrap_entry,
                        self._premise_now(idx), polys, fi, linear, squares, a, k, domains,
                    )
                    return Implied(
                        "nowrap-split",
                        (prem.tag, *prem.basis),
                        tuple(ranged),
                        solved=self._solved_tags_of(prem.expr),
                        proof=proof,
                    )
        return Unknown(
            "S: " + ("; ".join(notes) if notes else "no ranged sum premise"), kind
        )

    def _no_wrap_entry(
        self,
        reading: tuple[int, Expr, tuple],
        polys: list[P.Poly],
        fi: int,
        linear: dict,
        squares: list,
        a: Var,
        k: P.Key,
        domains: dict[Var, _Domain],
    ) -> int:
        """Rule S's proof of k = 0: NoWrap on a premise's sum factor, then Match.

        ``reading`` is the premise's entry, expression and solved values
        (_read_under), and ``polys`` its factors under those values. Factor
        ``fi`` is the sum S, with terms ``linear`` and ``squares``
        (_nonneg_terms); G is the product of the others. T is the term of S
        that holds ``a``, and G * T has the zero key k. ``domains`` are the
        domains of S's variables. With s and a pivot per square for the
        least bound (_no_wrap_witness): Match by s, if s != 1, gives
        G * (s * S) = 0; Interval gives each square's form L; NoWrap, with
        e = s * S, the a_i S's linear terms with their ranges, the L_k the
        squares' forms, concludes G * T = 0; Match gives k = 0.
        """
        p = self.p
        s, picks, bound = self._no_wrap_witness(linear, squares, domains)
        xs = sorted(linear)
        forms = self._no_wrap_forms(picks)
        if a in linear:
            term, ti = P.var_poly(a), xs.index(a)
        else:
            ti = next(j for j, (_, w, _) in enumerate(squares) if a in w)
            term, ti = forms[ti], len(xs) + ti
        try:
            g = P.const(1, p)
            for j, f in enumerate(polys):
                if j != fi:
                    g = P.mul(g, f, p, self.max_terms)
            gt = P.mul(g, term, p, self.max_terms)
        except P.ExpansionLimit:
            return self._hole(EqZero(k), (), "_rule_s")
        at = self._read_under(*reading)
        if s != 1:
            e = Written([self._poly_expr(g), "*", self._poly_expr(P.scale(polys[fi], s, p))])
            at = self.log.derive("Match", EqZero(e), (at,), c=s)
        premises, data = self._no_wrap_premises(at, linear, picks, forms, s, bound, g, domains)
        at = self.log.derive("NoWrap", EqZero(P.freeze(gt)), premises, T=ti, **data)
        lead = gt[k[0][0]]
        if lead == 1:
            return at
        return self.log.derive("Match", EqZero(k), (at,), c=pow(lead, p - 2, p))

    @staticmethod
    def _no_wrap_forms(picks: list[tuple[int, dict, int]]) -> list[P.Poly]:
        """Each square's form L = w.x + t, for its pivot's (c, w, t) in ``picks``."""
        forms = []
        for _, w, t in picks:
            form = {((v, 1),): wv for v, wv in w.items()}
            if t:
                form[()] = t
            forms.append(form)
        return forms

    def _no_wrap_premises(
        self,
        at: int,
        linear: dict,
        picks: list[tuple[int, dict, int]],
        forms: list[P.Poly],
        s: int,
        bound: int,
        g: P.Poly,
        domains: Mapping[Var, _Domain],
    ) -> tuple[tuple[int, ...], dict]:
        """NoWrap's premises and its data but T, for a sum S = sum c_i * a_i + sum c_k * L_k^2.

        ``at`` is the log entry for G * (s * S) = 0, for the scaling s and
        the product G of the other factors (``g``). S has the terms
        ``linear`` ({a_i: c_i}) and squares whose pivots' (c, w, t) are
        ``picks`` and whose forms are ``forms``; ``bound`` is the sum's
        least bound below p. The premises: ``at``, the range of each a_i in
        ``domains`` (by id), then Interval of each form over them.
        """
        p = self.p
        xs = sorted(linear)
        ranges = [domains[x].range_entry for x in xs]
        intervals = [self._interval_entry(form, domains)[0] for form in forms]
        data = {
            "c": tuple(s * linear[x] % p for x in xs),
            "d": tuple(s * c % p for c, _, _ in picks),
            "G": Polynomial(P.freeze(g)),
            "bound": bound,
        }
        return (at, *ranges, *intervals), data

    def _no_wrap_witness(
        self, linear: dict, squares: list, domains: dict[Var, _Domain]
    ) -> tuple[int, list[tuple[int, dict, int]], int]:
        """The scaling s, a pivot (c, w, t) per square, and the bound, for _no_wrap_terms's least bound.

        As _no_wrap_terms computes it, over ``domains``: the s among 1, -1
        and the inverses of the coefficients, and for that s each square's
        pivot, with the least sum of (s * c_i mod p) * hi_i over the linear
        terms and (s * c mod p) * M^2 over the squares, M the largest
        |w.x + t| over the ranges. The first s, in order, if several tie.
        """
        p = self.p
        sized = []  # per square: [(c, M^2, (c, w, t))] per pivot
        for readings, _, _ in squares:
            options = []
            for c, w, t in readings.values():
                lo = hi = _signed(t, p)
                for v, wv in w.items():
                    d, wv = domains[v], _signed(wv, p)
                    lo += wv * (d.lo if wv > 0 else d.hi)
                    hi += wv * (d.hi if wv > 0 else d.lo)
                options.append((c, max(abs(lo), abs(hi)) ** 2, (c, w, t)))
            sized.append(options)
        coeffs = list(linear.values()) + [c for options in sized for c, _, _ in options]
        best = None
        for s in sorted({1, p - 1} | {pow(c, p - 2, p) for c in coeffs}):
            picks = [min(options, key=lambda o, s=s: s * o[0] % p * o[1]) for options in sized]
            total = sum(s * c % p * domains[v].hi for v, c in linear.items())
            total += sum(s * c % p * m2 for c, m2, _ in picks)
            if best is None or total < best[0]:
                best = (total, s, [pick for _, _, pick in picks])
        total, s, picks = best
        return s, picks, total

    @staticmethod
    def _term_with(a: Var, linear: dict, squares: list) -> P.Poly | None:
        """The term of the sum that mentions a: a itself, or the affine form L_j."""
        if a in linear:
            return P.var_poly(a)
        for _, w, t in squares:
            if a in w:
                form = {((v, 1),): c for v, c in w.items()}
                if t:
                    form[()] = t
                return form
        return None

    @staticmethod
    def _term_vars(linear: dict, squares: list) -> set[Var]:
        return set(linear).union(*(w for _, w, _ in squares))

    def _other_factors_times(self, prem: _Premise, fi: int, term: P.Poly) -> P.Poly | None:
        """G * term, where G is the product of the premise's factors other than ``fi``."""
        g = term
        try:
            for j in range(len(prem.factors)):
                if j != fi:
                    f = self._factor_poly(prem, j)
                    if f is None:
                        return None
                    g = P.mul(g, f, self.p, self.max_terms)
        except P.ExpansionLimit:
            return None
        return g

    # ------------------------------------------------------------ rule L

    def _rule_l(self, q: Expr, defs: Defs) -> Verdict:
        """Rule L: q is written G * (t_1 + ... + t_n), and every G * t_j is implied.

        The reverse of rule S: there one premise G * sum gives each G * a_j
        (needing ranges); here the G * t_j, each proved by N, S or NZ, give
        G * sum. No side condition: q = sum of the G * t_j, and each is 0 in
        every model. Read off q's top-level factors as written; G is the
        product of the other factors, under the Defs and the solved equations.
        Each part is asked of the cheap check alone (_cheap_check), so a
        full check's verdict in the cache does not prove one.
        """
        factors = product_factors(q)
        if len(factors) < 2:
            return Unknown("L: not a product")
        lookup = self._expander(defs)
        try:
            polys = [P.expand(f, lookup, self.p, self.max_terms) for f in factors]
            for fi, f in enumerate(factors):
                terms = sum_terms(f)
                if len(terms) < 2:
                    continue
                g = P.const(1, self.p)
                for j, other in enumerate(polys):
                    if j != fi:
                        g = P.mul(g, other, self.p, self.max_terms)
                parts = []
                for sign, t in terms:
                    part = P.mul(g, P.expand(t, lookup, self.p, self.max_terms), self.p, self.max_terms)
                    pk = P.zkey(part, self.p)
                    v = self._cheap_check(pk)
                    if not isinstance(v, Implied):
                        break
                    parts.append((v, sign, part, pk))
                else:
                    merged = self._merged("sum", [v for v, _, _, _ in parts])
                    if any(v.proof is None for v, _, _, _ in parts):
                        return merged
                    return replace(merged, proof=_LazyProof(self._sum_split_entry, parts))
        except P.ExpansionLimit:
            return Unknown("L: expansion limit", "expansion-limit")
        return Unknown("L: no factor is a sum of implied terms")

    def _sum_split_entry(self, parts: list[tuple[Implied, int, P.Poly, P.Key]]) -> int:
        """Rule L's proof of q's key = 0: SumSplit of the parts, then Match.

        Each part is (its verdict, the sign of the term t in q's sum, G * t
        with t as written, its zero key). Match states each verdict's proof
        of the key as sign * G * t = 0; SumSplit concludes their sum, q's
        expansion; Match gives its key.
        """
        p = self.p
        premises, total = [], {}
        for v, sign, part, pk in parts:
            lead = part[pk[0][0]] if part else 0  # part is lead * pk
            premises.append(self._match_key(self._forced(v.proof), pk, lead * sign % p))
            total = P.add(total, part, p, sign)
        at = self.log.derive("SumSplit", EqZero(P.freeze(total)), premises)
        k = P.zkey(total, p)
        lead = total[k[0][0]] if total else 0
        if lead in (0, 1):
            return at
        return self.log.derive("Match", EqZero(k), (at,), c=pow(lead, p - 2, p))

    @staticmethod
    def _merged(rule: str, parts: Iterable[Implied], premises: Iterable[str] = ()) -> Implied:
        """One verdict resting on everything ``parts`` rest on (and ``premises``)."""
        parts = list(parts)
        return Implied(
            rule,
            tuple(sorted({t for v in parts for t in v.premises} | set(premises))),
            tuple(sorted({t for v in parts for t in v.ranges})),
            solved=tuple(sorted({t for v in parts for t in v.solved})),
            chosen=tuple(dict.fromkeys(c for v in parts for c in v.chosen)),
        )

    # ------------------------------------------------------------ rule U

    def _rule_u(self, q: Expr, a: P.Poly, used: list[str], names: set[str], defs: Defs) -> Verdict:
        """Rule U (unit cancel): q, expanded to ``a``, mentions inverse atoms.

        An atom inv(d) enters q only through a quotient's branch n * inv(d),
        which rule I picks where d is known nonzero. clear_denominators
        multiplies q by each such d found in the nonzero index (as this
        solver reads it), which keeps q's zeros because d != 0, and the
        product is decided by the full check, as a query with no inverse is
        (N, S and NZ, then QC; not L, which reads a query as written, and
        the product was never written). An atom left over (its d not known
        nonzero) or squared is a decline. Nothing is cached under q's key:
        the verdict depends on the nonzero index, not only on q.
        Its proof (pending, _unit_cancel_entry) is UnitCancel to a's key,
        then Match to a and the Rewrites back to q as asked (_PendingProof).
        """
        k = P.zkey(a, self.p)
        lead = a[k[0][0]]  # a is lead * k; it mentions an atom, so it is not 0
        try:
            atoms = P.variables_of(a) & self._inverse_of.keys()
            # As this solver reads them: a fork may have solved more since.
            inverse_of = {i: self._apply_solved(self._inverse_of[i]) for i in atoms}
            # A d that Sol made a nonzero constant c: inv(d) is the number 1/c.
            consts = {
                i: P.const(pow(d[()], self.p - 2, self.p), self.p)
                for i, d in inverse_of.items()
                if d.keys() == {()}
            }
            if consts:
                a = P.substitute(a, consts.get, self.p, self.max_terms)
            nonzero = self._nonzero_keys()
            cleared = P.clear_denominators(a, inverse_of, nonzero, self.p, self.max_terms)
        except P.ExpansionLimit:
            return Unknown("expansion limit", "expansion-limit")
        if cleared is None:
            return Unknown("U: an inverse occurs squared", "opaque")
        a, keys = cleared
        left = P.variables_of(a) & atoms
        if left:
            names_left = ", ".join(sorted(self.table.name(i) for i in left))
            return Unknown(
                f"U: {names_left}: inverse of a polynomial not known nonzero", "quotient"
            )
        cleared_key = P.zkey(a, self.p)
        v = self._decide_full(cleared_key)
        if not isinstance(v, Implied):
            return Unknown(f"U: {v.note}", "quotient")
        rule = "unit-cancel" if keys else v.rule
        merged = self._merged(rule, [v], {t for key in keys for t in nonzero[key].tags})
        # q and every d were read under the solved equations.
        written = set().union(*(P.variables_of(self._inverse_of[i]) for i in atoms))
        qvars = self._q_vars(names, defs)
        mine = self._solved_tags(qvars | written)
        # What each d != 0 rests on, as read now: (the atom, d, d now, its
        # index entry read or None for a constant, the values that entry
        # was read under, d's solved values).
        units = []
        for i in sorted(atoms):
            d, now = self._inverse_of[i], inverse_of[i]
            read = None if i in consts else nonzero[P.zkey(now, self.p)]
            values = () if read is None else self._solved_values(P.variables_of(read.e))
            units.append((i, d, now, read, values, self._solved_values(P.variables_of(d))))
        unit_cancel = _LazyProof(self._unit_cancel_entry, k, units, cleared_key, v)
        return replace(
            merged,
            defs=tuple(used),
            solved=tuple(sorted(set(merged.solved) | set(mine))),
            proof=_PendingProof(self, unit_cancel, q, k, lead, used, defs, self._solved_list(qvars)),
        )

    def _unit_cancel_entry(self, k: P.Key, units: list[tuple], cleared_key: P.Key, verdict: Implied) -> int:
        """Rule U's proof of k = 0: UnitCancel from each d != 0 and q' = 0, q' the goal cleared of its inverses.

        ``units`` holds, for each atom inv(d) of k, by id: the atom, d as the
        atom's definition writes it, d under the solved equations, its
        index entry (as _NonzeroRead; None if d reads as a constant c) and
        the values that entry was read under, and d's own solved values.
        d != 0 is the entry read and scaled (or NonzeroConst), read back to
        d as written. An atom whose d reads as c is the number 1/c: its
        UnitCancel gives inv - 1/c = 0 (_unit_value), and Rewrites by those
        carry the rest from k with the numbers put in back to k. For the
        other atoms, each once in each term: q' is k times each d, with
        h * inv(d) * d written as h, one atom at a time (k = h * inv + r
        becomes h + r * d, and the cofactor of d * inv - 1 is h times the
        d's cleared after it). Under the solved values, q' is the cleared
        goal that ``verdict`` proved, up to a constant: Match of that proof
        (of ``cleared_key`` = 0), read back to q'. A Hole if a polynomial
        grows over the bound.
        """
        p, limit = self.p, self.max_terms
        tags = (*verdict.premises, *verdict.solved)
        constants = [u for u in units if u[3] is None]
        try:
            numbers = {i: P.const(pow(now[()], p - 2, p), p) for i, _, now, *_ in constants}
            q = numbered = P.substitute(dict(k), numbers.get, p, limit)
            nonzero, inverses, cofactors, held = [], [], [], {}
            for i, d, now, read, values, own in units:
                if read is None:
                    continue
                at = self._nonzero_entry(now, read, values)
                nonzero.append(self._read_back(at, d, own, NonZero))
                inverses.append(Variable(i))
                held.update((x, (x, eq, t)) for x, eq, t in own)
                h, r = P.split_linear(q, i)
                cofactors = [P.mul(c, d, p, limit) for c in cofactors] + [h]
                q = P.add(h, P.mul(r, d, p, limit), p)
            if len(q) > limit:
                raise P.ExpansionLimit
            qvars = P.variables_of(q)
            values = tuple(held[x] for x in sorted(held) if x in qvars)
            reading = P.substitute(q, {x: t for x, _, t in values}.get, p, limit)
        except P.ExpansionLimit:
            return self.log.hole(EqZero(k), "_rule_u", tags)
        if P.zkey(reading, p) != cleared_key:  # by the arithmetic, never
            return self.log.hole(EqZero(k), "_rule_u", tags)
        lead = reading[cleared_key[0][0]] if reading else 0  # reading is lead * cleared_key
        at = self._proof_or_hole(verdict, EqZero(cleared_key), "_rule_u")
        at = self._read_back(self._match_key(at, cleared_key, lead), q, values, EqZero)
        if nonzero:
            data = {"inverses": inverses, "cofactors": [Polynomial(P.freeze(h)) for h in cofactors]}
            at = self.log.derive("UnitCancel", EqZero(P.freeze(numbered)), (*nonzero, at), **data)
        put_in = [(i, self._unit_value(i, d, now, own), numbers[i]) for i, d, now, _, _, own in constants]
        return self._read_back(at, dict(k), tuple(put_in), EqZero)

    def _unit_value(self, i: Var, d: P.Poly, now: P.Poly, own: tuple) -> int:
        """The log entry for inv - 1/c = 0: inv is the atom of d, which reads as the constant c under ``own``.

        UnitCancel with q = inv - 1/c: d * q is d * inv - d/c, which is
        1 - d/c modulo d * inv - 1 (cofactor 1). d != 0 is NonzeroConst of
        c read back to d, and 1 - d/c reads as 0: Zero, read back.
        """
        p = self.p
        inv_c = pow(now[()], p - 2, p)
        q = P.add(P.var_poly(i), P.const(inv_c, p), p, -1)
        cleared = P.add(P.const(1, p), P.scale(d, inv_c, p), p, -1)
        nonzero = self._read_back(self._nonzero_const(now[()]), d, own, NonZero)
        zero = self._read_back(self._zero_proof(), cleared, own, EqZero)
        data = {"inverses": [Variable(i)], "cofactors": [Polynomial(P.freeze(P.const(1, p)))]}
        return self.log.derive("UnitCancel", EqZero(P.freeze(q)), (nonzero, zero), **data)

    # ------------------------------------------------------------ rule I

    def _rule_i(self, goal: Goal, defs: Defs, conds: list[str]) -> Verdict:
        """The goal mentions f := Cond(g, z, nz): resolve each f, or split (rule I).

        A quotient is such an f: Quotient(n, d) is the Cond (d, 0, n * inv(d)).
        Each guard g is read in this solver, under the solved equations
        (_classify):
        - zero: the cheap check proves g = 0, so f is z;
        - nonzero: g is a nonzero constant or in the nonzero index, so f is nz;
        - open: neither.
        With no open guard the goal is asked again under the resolved
        definitions (a branch may itself be a Cond or a Quotient, and a
        quotient's branch n * inv(d) goes to rule U). Otherwise rule I
        splits on the first open guard (_rule_i_split), with the guards
        resolved here staying resolved in both forks. Either way the verdict
        also rests on what this solver read of the guards: the verdicts of
        the zero ones, the nonzero index entries of the nonzero ones, and
        the solved equations each guard read (and the split one) was read
        under. Nothing is cached: the verdict depends on the definitions.
        Its proof is the goal's under the resolved definitions (_Resolved):
        each resolved f := z (or nz) is CaseZero (CaseNonzero) from f's
        definition, whose Def leaf is the Case, and g = 0 (g != 0) read back
        to g as the definition writes it (_case_entry). If this fork has no
        model (_nonzero_contradicted), the goal follows by ExFalso.
        """
        vacuous = self._nonzero_contradicted()
        if vacuous is not None:  # no model is in this fork: anything holds
            proof = _LazyProof(self._ex_falso, vacuous.proof, _goal_fact(goal))
            return replace(vacuous, defs=tuple(conds), proof=proof)
        resolved, zeros, nonzero_tags, read, opened = defs, [], set(), set(), None
        derived: dict[Var, _LazyProof] = {}
        for name in conds:
            f = self._var(name)
            g, z, nz = defs.conds[f]
            if g is None:
                return Unknown("expansion limit", "expansion-limit")
            written = P.variables_of(g)
            try:
                now = self._apply_solved(g)
            except P.ExpansionLimit:
                return Unknown("expansion limit", "expansion-limit")
            c = self._classify(now)
            if c is not None:
                branch = z if isinstance(c, _GuardZero) else nz
                resolved = self.extend_defs(resolved, name, branch)
                values = self._solved_values(written)
                derived[f] = _LazyProof(self._case_entry, defs, f, branch, g, now, values, c)
                read |= written
                if isinstance(c, _GuardZero):
                    zeros.append(c.verdict)
                else:
                    nonzero_tags.update(c.tags)
            elif opened is None:
                opened = (name, now)
                read |= written
        if derived:
            resolved = _Resolved(
                resolved.polys, resolved.opaque, resolved.owner, resolved.conds, defs, derived
            )
        if opened is not None:
            v = self._rule_i_split(goal, resolved, conds, *opened)
        else:
            v = self._entail_one(goal, resolved)
        solved = self._solved_tags(read)
        if not isinstance(v, Implied) or not (zeros or nonzero_tags or solved):
            return v
        merged = self._merged(v.rule, [v, *zeros], nonzero_tags)
        return replace(
            merged,
            defs=v.defs,
            chosen=v.chosen,
            solved=tuple(sorted(set(merged.solved) | set(solved))),
            proof=v.proof,
        )

    def _case_entry(
        self,
        defs: Defs,
        f: Var,
        branch: object,
        g: P.Poly,
        now: P.Poly,
        values: tuple[tuple[Var, int, P.Poly], ...],
        guard: _GuardZero | _GuardNonzero,
    ) -> int:
        """Rule I's proof of f := ``branch``: CaseZero or CaseNonzero from f := (g = 0 ? z : nz) in ``defs``.

        ``g`` is the guard as the definition writes it, ``now`` the guard
        under the solved values ``values`` (as _read_under takes them), and
        ``guard`` what _classify read of it. The premise g = 0 is the cheap
        check's proof of now's key, matched to now = 0; g != 0 is
        NonzeroConst for a constant, or the index entry read under the
        solved equations. Either is read back to g as written (_read_back).
        The conclusion is f - t = 0 for a polynomial branch t, or the
        branch's Case.
        """
        name = self.table.name(f)
        case = self._def_entry(defs, f)
        fact = self._def_fact(self.make_defs({name: branch}), f)
        if fact is None or not isinstance(self.log[case].fact, CaseDef):
            # A branch too big to write: a Hole for the conclusion (a rule
            # that reads a Case it cannot write makes its own Hole).
            return self.log.hole(fact or EqZero(self._var_term(f)), "_rule_i", (name,))
        if isinstance(guard, _GuardZero):
            k = P.zkey(now, self.p)
            lead = now[k[0][0]] if now else 0  # now is lead * k
            at = self._match_key(self._proof_or_hole(guard.verdict, EqZero(k), "_rule_i"), k, lead)
            rule, kind = "CaseZero", EqZero
        else:
            if guard.read is None:
                at = self._nonzero_const(now[()])
            else:
                at = self._nonzero_entry(now, guard.read, guard.values)
            rule, kind = "CaseNonzero", NonZero
        return self.log.derive(rule, fact, (case, self._read_back(at, g, values, kind)))

    def _rule_i_split(
        self, goal: Goal, defs: Defs, conds: list[str], fname: str, g: P.Poly
    ) -> Verdict:
        """Rule I: split on f's guard g: the goal Implied in both forks gives the goal.

        One fork assumes g != 0 (nonzero index), the other g = 0 (a premise);
        every model of this solver is a model of one of them. Each fork is
        asked the goal again, so it resolves f, and every other definition
        with the same guard, and splits on any other open guard itself, at
        most COND_CAP forks deep. The proof (pending, _split_entry) is
        Split over the two forks' proofs of the goal's fact, which
        discharges their assumptions.
        """
        if self._i_depth >= COND_CAP:
            return Unknown(f"I: forks nested over the cap of {COND_CAP}", "opaque")
        seeds = P.variables_of(g)
        for n in _goal_names(goal):
            seeds |= self._seed_vars(n, defs)
        parts, assumed, cases = [], [], []
        for nonzero, case in ((True, "!= 0"), (False, "= 0")):
            tag = f"assume {fname}'s guard {case}"
            fork = self._assuming(g, seeds & self.declared, tag, nonzero=nonzero)
            if fork is None:
                return Unknown(f"I: case {fname}'s guard {case}: fork over the cap", "cond")
            v = fork._entail_one(goal, defs)
            if not isinstance(v, Implied):
                # A decline inside the fork stays a decline; else the case failed.
                kind = v.kind if v.kind in ("opaque", "expansion-limit") else "cond"
                return Unknown(f"I: case {fname}'s guard {case}: {v.note}", kind)
            parts.append(v)
            assumed.append(tag)
            cases.append((fork, v))
        merged = replace(self._merged("cond-split", parts, assumed), defs=tuple(conds))
        zero_first = cases[::-1]  # Split lists the case c = 0 first
        return replace(merged, proof=_LazyProof(self._split_entry, _goal_fact(goal), zero_first))

    def _split_entry(self, goal: Fact, cases: list[tuple[PolySolver, Implied]]) -> int:
        """Rule I's proof of ``goal``: Split over the forks for g = 0 and g != 0, in that order.

        ``cases`` holds each fork and its verdict on the goal. The fork's
        proof, and every entry it rests on in the fork, become entries of
        this log (Log.adopt), as does the fork's Assume leaf, which the
        Split discharges. A Hole stands for a fork's proof if its rules do
        not record their steps.
        """
        roots, leaves = [], []
        for fork, v in cases:
            root = fork._proof(v)
            if root is None:
                root = self.log.hole(goal, "_rule_i_split", (*v.premises, *v.solved))
            else:
                self.log.adopt(fork.log, root)
            (leaf,) = fork._assumed
            self.log.adopt(fork.log, leaf)
            roots.append(root)
            leaves.append(leaf)
        return self.log.derive("Split", goal, roots, discharges=leaves)

    def _seed_vars(self, name: str, defs: Defs) -> set[Var]:
        """The declared variables behind ``name``: itself, or those its definition mentions."""
        try:
            v = self._var(name)
        except UndefinedVariable:
            return set()
        if v in self.declared:
            return {v}
        if v in defs.polys:
            return P.variables_of(defs.polys[v]) if defs.polys[v] else set()
        if v in defs.conds:
            g, z, nz = defs.conds[v]
            out = P.variables_of(g) if g else set()
            for b in (z, nz):
                if isinstance(b, Expanded):
                    out |= P.variables_of(b.poly) if b.poly else set()
                else:
                    out |= {self._var(n) for n in _rhs_names(b)}
            return out
        return set()

    def _nonzero_contradicted(self) -> Implied | None:
        """Some e assumed nonzero has e = 0 implied: then this fork has no model.

        The verdict rests on e = 0 and the tags of the entry. Its proof
        (pending, _conflict_entry) is of bottom, not of a goal: Conflict of
        the entry read under the solved equations, e != 0, and the proof of
        e = 0. A rule that uses it concludes its goal by ExFalso.
        """
        for e, tags, entry in self._nonzero:
            try:
                a = self._apply_solved(e)
            except P.ExpansionLimit:
                continue
            k = P.zkey(a, self.p)
            v = self._decide_cached(k)
            if isinstance(v, Implied):
                read = _NonzeroRead(tags, a, e, entry)
                proof = _LazyProof(self._conflict_entry, read, self._solved_values(P.variables_of(e)), k, v)
                v = self._with_solved_tags(v, P.variables_of(e))
                return replace(self._merged("trivial", [v], tags), solved=v.solved, proof=proof)
        return None

    def _conflict_entry(self, read: _NonzeroRead, values: tuple, k: P.Key, verdict: Implied) -> int:
        """The log entry for bottom: Conflict of an index entry e != 0 and e = 0 (_nonzero_contradicted).

        ``read`` is the entry as it read, under the solved values
        ``values``, when ``verdict`` proved its zero key k = 0. The entry
        read under them is a != 0, and Match of the proof gives a = 0.
        """
        a = read.poly
        nonzero = self._index_reading(read, values)
        lead = a[k[0][0]] if a else 0  # a is lead * k
        zero = self._match_key(self._proof_or_hole(verdict, EqZero(k), "_nonzero_contradicted"), k, lead)
        return self.log.derive("Conflict", Bottom(), (nonzero, zero))

    def _ex_falso(self, bottom: object, goal: Fact) -> int:
        """The log entry for ``goal`` by ExFalso, from ``bottom``: a proof of bottom (an entry, or pending)."""
        return self.log.derive("ExFalso", goal, (self._forced(bottom),))

    def _nonzero_keys(self) -> dict[P.Key, _NonzeroRead]:
        """The nonzero index as it reads now: zero key -> the first entry with that key, read.

        Each entry is read under the solved equations (the fork may have
        solved more since the assumption). Cached until the solved equations
        or the index change.
        """
        stamp = (self._solved_version, len(self._nonzero))
        if self._nonzero_keys_cache[0] == stamp:
            return self._nonzero_keys_cache[1]
        out: dict[P.Key, _NonzeroRead] = {}
        for e, tags, entry in self._nonzero:
            try:
                a = self._apply_solved(e)
            except P.ExpansionLimit:
                continue
            k = P.zkey(a, self.p)
            if k != P.ZERO and k not in out:
                out[k] = _NonzeroRead(tags, a, e, entry)
        self._nonzero_keys_cache = (stamp, out)
        return out

    def _classify(self, g: P.Poly) -> _GuardZero | _GuardNonzero | None:
        """What this solver knows of a guard g (under Sol); None if nothing (rule I).

        Zero first, by the cheap check (_cheap_check): a g both zero and
        assumed nonzero is caught before (_nonzero_contradicted).
        """
        k = P.zkey(g, self.p)
        zero = self._cheap_check(k)
        if isinstance(zero, Implied):
            return _GuardZero(zero)
        if P.is_constant(k):
            return _GuardNonzero((), None, ())
        read = self._nonzero_keys().get(k)
        if read is None:
            return None
        return _GuardNonzero(read.tags, read, self._solved_values(P.variables_of(read.e)))

    def _inverse(self, d: P.Poly) -> P.Poly:
        """``1 / d``: a constant if d is one, else c * I for the inverse atom I of D.

        d = c * D with D monic; I is shared by every d with the same zero
        key. Only a name: I * D = 1 is used only where D is known nonzero
        (rule U, through the nonzero index).
        """
        k = P.zkey(d, self.p)
        c_inv = pow(P.lead_coeff(d), self.p - 2, self.p)
        if P.is_constant(k):
            return P.const(c_inv, self.p)
        atom = self._atom_for.get(k)
        if atom is None:
            atom = self.table.fresh("inv")
            self._atom_for[k] = atom
            self._inverse_of[atom] = dict(k)
        return P.scale(P.var_poly(atom), c_inv, self.p)

    def _assuming(
        self,
        a: P.Poly,
        seeds: set[Var],
        tag: str,
        nonzero: bool = False,
        also: Iterable[P.Poly] = (),
    ) -> PolySolver | None:
        """The fork for the assumption ``a = 0`` (or ``a != 0``): a child solver, or None over the cap.

        ``also``: further assumptions b = 0, as premises under ``tag`` too
        (rule QC's fork pins several variables).

        It gets, on the same table: the premises within FORK_HOPS of
        ``seeds`` (as written, with their tags), the closed gated ranges
        over their variables (as copies: one that opens in the fork stays
        closed here), the solved equations those premises and gated ranges
        mention, the domains of the variables involved, this solver's
        nonzero index, and the assumption under ``tag``: the
        premise ``a``, or with ``nonzero`` the entry ``a`` in the nonzero
        index. A name whose premise it gets stays e's name there; the names
        it makes itself have suffixes of their own (_new_name). Then its
        work list runs, and for ``a = 0`` the equations read
        off ``a``'s squares are checked (add_solved_all). Every copied
        fact holds in every model of this solver (invariant I), so every
        such model with the assumption is a model of the fork's inputs:
        what the fork proves holds in all of them. Leaving facts out is
        sound. A contradiction in the fork means no model has the
        assumption; nothing is made of that. The fork is one rule I fork
        deeper (COND_CAP). Rule NZ' proposes only in add_solved_all. So a fork that only
        propagates (a != 0, or an a that is not a sum of squares) replaces
        nothing by NZ''s equations; a fork that checks its square equations
        lets NZ' propose there, after them. The Assume leaves of the
        assumptions are the fork's ``_assumed``, in order: what Split (and
        Cases) discharge.
        """
        ids: set[int] = set()
        frontier, seen = set(seeds), set()
        for _ in range(FORK_HOPS):
            new = {i for v in frontier - seen for i in self._coi_premise_ids(v)} - ids
            seen |= frontier
            ids |= new
            if len(ids) > FORK_PREMISE_CAP:
                return None
            frontier = set()
            for i in new:
                frontier |= self._vars_under_solved(self._premises[i].vars)
        self.forks += 1
        child = PolySolver(
            self.table,
            (),
            self.p,
            self.max_terms,
            self._use_constants,
            self._use_one_hot,
            self._use_case_split,
            self.case_split_trigger,
            self._use_nowrap_pins,
            self._use_integer_bounds,
            self._use_nonzero_factors,
            self._use_range_transfer,
            self._use_query_split,
            self._use_gated_ranges,
            self._use_qc_forks,
            self._use_case_hull,
        )
        child.log = self.log.child()
        child.declared = self.declared
        child._fresh = set(self._fresh)
        child._fresh_names = set(self._fresh_names)
        child._name_count = self._name_count
        child._name_leaves = self._name_leaves
        child._inverse_of, child._atom_for = self._inverse_of, self._atom_for
        child._nonzero = list(self._nonzero)
        child._i_depth = self._i_depth + 1
        involved = set(seeds)

        def take(vs: Iterable[Var]) -> None:
            # Each variable is involved, or solved: then its equation and
            # its value's variables are.
            for v in vs:
                value = self._solved.get(v)
                if value is None:
                    involved.add(v)
                elif v not in child._solved:
                    child._solved[v] = value
                    child._solved_tag[v] = self._solved_tag[v]
                    child._solved_entry[v] = self._solved_entry[v]
                    for u in P.variables_of(value):
                        child._occurs_in[u].add(v)
                        involved.add(u)

        for i in ids:
            take(self._premises[i].vars)
        gated = [
            gr
            for gr in self._gated
            if not gr.opened and not self._vars_under_solved(gr.vars).isdisjoint(involved)
        ]
        for gr in gated:
            take(gr.vars)
        for v in involved:
            if v in self._domains:
                child._domains[v] = self._domains[v]
        copied = {}
        for i in sorted(ids):
            prem = self._premises[i]
            copied[i] = child._add_premise(prem.expr, prem.tag, prem.basis, entry=prem.entry)
        # A name is e's in the fork too if the fork holds its premise.
        child._name_premise.update((r, copied[i]) for r, i in self._name_premise.items() if i in copied)
        child._names_read_at = -1
        for gr in gated:
            child._add_gated(replace(gr))
        if nonzero:
            assumed = child.log.leaf("Assume", NonZero(P.freeze(a)), tag=tag)
            child._assumed = (assumed,)
            child._nonzero.append((a, (tag,), assumed))
            child._settle()
        else:
            ai = len(child._premises)
            for b in (a, *also):
                assumed = child.log.leaf("Assume", EqZero(P.freeze(b)), tag=tag)
                child._assumed += (assumed,)
                child._add_premise(self._poly_expr(b), tag, entry=assumed)
            child._settle()
            # The assumption may be a sum of squares, e.g. sum (a_i - b_i)^2. Its
            # equations a_i = b_i are proposed like any hint, and rule S checks
            # them; in that call rule NZ' proposes too, after them.
            proposed = child._square_equations(ai, tag)
            if proposed:
                child.add_solved_all(proposed)
        self.gated_ranges_opened_in_forks += (
            child.gated_ranges_opened + child.gated_ranges_opened_in_forks
        )
        return child

    def _settle(self) -> None:
        """A new fork: narrow domains by the nonzero index and propagate, until both are done.

        Propagation can pin or narrow a variable so that an entry's root
        becomes an end of its domain, and the other way round.
        """
        self._narrow_by_nonzero()
        self.propagate()
        while self._narrow_by_nonzero():
            self.propagate()

    def _narrow_by_nonzero(self) -> bool:
        """Remove from x's domain the root of a nonzero entry a*x + b at its end; True if any.

        Premise: e = a*x + b (under the solved equations) is in the nonzero
        index, so x != -b/a in every model of this fork. If the root is x's
        lo (or hi) it is removed, and so is a root in x's finite set of
        values. Repeated until nothing changes, as one removal can bring
        another root to the end (x != 0, then x != 1). Tags: the domain's and
        the assumption's. The entries: the index entry read under the
        solved equations, NonzeroMul by 1/a (NonzeroConst) to x - v != 0,
        then ExcludeRoot on x's set, or ExcludeLow (ExcludeHigh) on its
        range.
        """
        any_change, changed = False, True
        while changed:
            changed = False
            for e, tags, entry in self._nonzero:
                try:
                    a = self._apply_solved(e)
                except P.ExpansionLimit:
                    continue
                vs = P.variables_of(a)
                if len(vs) != 1:
                    continue
                (x,) = vs
                lin = ((x, 1),)
                if not a.keys() <= {(), lin} or not a.get(lin):
                    continue
                root = -a.get((), 0) * pow(a[lin], self.p - 2, self.p) % self.p
                d = self._domains.get(x)
                if d is None or d.lo == d.hi:
                    continue
                read = _NonzeroRead(tags, a, e, entry)
                if d.values is not None:
                    if root in d.values:
                        excluded = self._exclusion(x, root, read, d, "ExcludeRoot")
                        changed |= self._narrow_domain(
                            x, d.lo, d.hi, list(tags), d.values - {root}, entry=excluded
                        )
                elif root == d.lo:
                    excluded = self._exclusion(x, root, read, d, "ExcludeLow")
                    changed |= self._narrow_domain(x, d.lo + 1, d.hi, list(tags), entry=excluded)
                elif root == d.hi:
                    excluded = self._exclusion(x, root, read, d, "ExcludeHigh")
                    changed |= self._narrow_domain(x, d.lo, d.hi - 1, list(tags), entry=excluded)
            any_change |= changed
        return any_change

    def _exclusion(
        self, x: Var, v: int, read: _NonzeroRead, d: _Domain, rule: str
    ) -> Callable[[], int]:
        """The log entry, made when called, for x's domain ``d`` without the root v of the index entry ``read``.

        ``read`` is a*x + b != 0 with v = -b/a. Read under the solved
        equations and NonzeroMul by 1/a (_nonzero_entry), it gives
        x - v != 0. ``rule`` removes v: ExcludeRoot from x's set,
        ExcludeLow (v is lo) or ExcludeHigh (v is hi) from x's range.
        """

        def excluded() -> int:
            term = self._var_term(x)
            f = {((x, 1),): 1}
            if v:
                f[()] = -v % self.p
            values = self._solved_values(P.variables_of(read.e))
            nonzero = self._nonzero_entry(f, read, values)
            if rule == "ExcludeRoot":
                return self.log.derive(rule, InSet(term, d.values - {v}), (nonzero, d.set_entry))
            lo, hi = (d.lo + 1, d.hi) if rule == "ExcludeLow" else (d.lo, d.hi - 1)
            return self.log.derive(rule, Range(term, lo, hi), (nonzero, d.range_entry))

        return excluded

    def _in_fork(self) -> bool:
        return self._i_depth > 0

    def _poly_expr(self, a: P.Poly) -> Expr:
        """A polynomial written back as an expression over names."""
        out: Expr = 0
        for m, c in sorted(a.items()):
            term: Expr = c
            for v, e in m:
                for _ in range(e):
                    term = [term, "*", self.table.name(v)]
            out = term if out == 0 and not isinstance(out, list) else [out, "+", term]
        return out

    # ------------------------------------------------------------ rules D, O, S', IB and NZ'

    def _propagate_premise(self, i: int) -> None:
        """Read premise i under the solved equations, and apply rule D, or NZ', O, S' and IB."""
        vs = self._vars_now(i)
        if self._gates_by_var:
            # Rule GR's trigger: a gate over these variables may be provable now.
            for v in vs | self._premises[i].vars:
                self._gates_to_test |= self._gates_by_var.get(v, set())
        if len(vs) == 1:
            self._rule_d(i, *vs)
            return
        if len(vs) > 1 and self._in_fork():
            self._rule_d_nonzero(i)
        if len(vs) > 1 and self._use_nonzero_factors:
            self._rule_nz_prime(i)
        if vs and self._use_one_hot and all(self._in_01(v) for v in vs):
            self._rule_o(i)
        ranged = vs and all(v in self._domains for v in vs)
        if ranged and self._use_nowrap_pins:
            self._rule_s_pins(i)
        if ranged and self._use_integer_bounds:
            self._rule_ib(i)
        elif (
            len(vs) > 1
            and self._use_integer_bounds
            and sum(v not in self._domains for v in vs) == 1
            and (OPEN_END_EVERYWHERE or not self._fresh.isdisjoint(vs))
        ):
            self._rule_ib_open(i)

    def _rule_ib(self, i: int) -> None:
        """Rule IB: read linear premise i as an integer equation, and narrow its variables.

        Example: x + 2y - 5 = 0 with x in [0, 3] and y in [0, 255]. As an
        integer, x + 2y - 5 lies in [-5, 508], well inside (-p, p), and it
        is a multiple of p (it is 0 in F_p), so it is 0. Then 2y = 5 - x
        lies in [2, 5], so y is in [1, 2]. The premise is queued again, and
        now x = 5 - 2y lies in [1, 3].

        The steps:
        1. _integer_sum reads the premise as an integer sum: each
           coefficient becomes a small signed integer, and each term's value
           lies in an interval read off the domains, so the sum lies in
           [lo, hi]. The integer sum is congruent to the premise, so it is
           a multiple of p. If -p < lo and hi < p, that multiple is 0 (Lean:
           rule_IB). If 0 is not even in [lo, hi], no model has the
           premises (a contradiction): nothing is used.
        2. The sum being 0, each term equals minus the other terms, which
           lie in [lo - term.lo, hi - term.hi]. So the term lies in
           [term.hi - hi, term.lo - lo] (term_bounds).
        3. _narrow_term makes that a domain: for w * x, x's range divided
           by w, rounded inwards (rule_IB_narrow); for a group term, the
           members whose weight is outside the bound are 0.

        One-hot groups (rule O's) make shift amounts work: in
        32 q + bit + 8 limb = 31 with q in [0, 7], bit = sum_i i * b_i and
        limb = sum_j j * l_j over one-hot markers, step 2 gives q = 0, then
        8 limb in [24, 31], so l_3 = 1, then bit = 7, so b_7 = 1.

        Every narrowing goes through _narrow_domain, tagged with the
        premise, the groups used and the domains read, and queues the
        premises over the variable again: that is how a narrowing passes
        along a chain of premises. At most INTEGER_BOUNDS_CAP narrowing
        rounds per premise (a policy).

        The range a term w * x gives x rests on Match by k (Scaling),
        Interval and ExactZero, which give N(k * e) = 0 for the key e, then
        Interval of the other terms and IntBound (_int_bound_entry). With
        groups, each integer range is Interval of the terms outside them,
        then IntervalGroup once per group (_sum_interval_entry); a member
        that is 0 rests on IntBoundGroup, and the one member left on
        OneHotLast (_narrow_term).
        """
        lin = self._linear(self._premise_key(i))
        if lin is None or len(lin[0]) < 2:
            return  # not linear, or one variable (rule D's)
        if self._integer_bound_rounds[i] >= INTEGER_BOUNDS_CAP:
            return
        coeffs, c0 = lin
        if any(x not in self._domains for x in coeffs):
            return
        groups = self._ib_groups(i, coeffs) if self._use_one_hot else []
        total = self._integer_sum(coeffs, c0, groups)
        if total is None:
            return  # it may wrap around p
        if not total.lo <= 0 <= total.hi:
            self.integer_bound_contradictions += 1
            return
        read = set(coeffs).union(*(members for _, members, _ in groups))
        tags = self._premise_tags(i) + [t for g, _, _ in groups for t in self._premise_tags(g)]
        tags += self._domain_tags(sorted(read, key=self.table.name))
        narrowed = False
        steps = (i, total, {})  # the premise, its reading and the steps its narrowings share
        for term in total.terms:
            # term = -(the other terms), and those lie in [total.lo - term.lo, total.hi - term.hi].
            changed = self._narrow_term(term, term.hi - total.hi, term.lo - total.lo, tags, steps)
            if changed is None:
                self.integer_bound_contradictions += 1
                return
            narrowed |= changed
        if narrowed:
            self._integer_bound_rounds[i] += 1

    def _rule_ib_open(self, i: int) -> None:
        """Rule IB's open end: a linear premise whose variables are all ranged but one, y.

        Example: r - v + 1 = 0 with r in [0, 255] (a fresh name for v - 1)
        gives v in [1, 256]. Premise i reads c0 + sum c_x * x + c_y * y = 0,
        so y = k * (c0 + sum c_x * x) with k = -1/c_y. Each k * c_x is read
        as a small signed integer w_x, and each x over its range (a one-hot
        group's members as one term, as rule IB reads them), so the integer
        Y = k*c0 + sum w_x * x lies in some [lo, hi], and Y is congruent to
        y. If [lo, hi] crosses no multiple of p, lo // p = hi // p = j, then
        y's representative is Y - j*p, in [lo - j*p, hi - j*p] (Lean:
        rule_IB_open). Otherwise nothing: y may be either side of the
        multiple. The range goes through _narrow_domain, tagged with the
        premise, the groups used and the domains read. Once y is ranged,
        rule IB reads the premise as a whole. The range rests on Match,
        Interval, Reduce and Rewrite (_open_end_entry); with groups, the
        integer range of t is Interval of its terms outside them, then
        IntervalGroup once per group.
        A policy (_propagate_premise): only premises that mention a fresh
        name are read, unless OPEN_END_EVERYWHERE. Everywhere, every
        variable an equality ties to a ranged one gets a range; on the keccak
        solver pass that cost 16% and decided nothing more.
        """
        lin = self._linear(self._premise_key(i))
        if lin is None or len(lin[0]) < 2:
            return
        if self._integer_bound_rounds[i] >= INTEGER_BOUNDS_CAP:
            return
        coeffs, c0 = lin
        open_vars = [x for x in coeffs if x not in self._domains]
        if len(open_vars) != 1:
            return
        (y,) = open_vars
        p = self.p
        k = (p - pow(coeffs[y], p - 2, p)) % p  # -1 / c_y
        others = {x: c for x, c in coeffs.items() if x != y}
        groups = self._ib_groups(i, others) if self._use_one_hot else []
        grouped = {m for _, members, _ in groups for m in members}
        lo = hi = _signed(c0 * k % p, p)
        for x, c in others.items():
            if x not in grouped:
                w, d = _signed(c * k % p, p), self._domains[x]
                lo += min(w * d.lo, w * d.hi)
                hi += max(w * d.lo, w * d.hi)
        for _, members, _ in groups:
            if all(self._domains[m].hi < 1 for m in members):
                self.integer_bound_contradictions += 1  # no member can be 1: no model
                return
            # One member is 1, so the group's part is one of its weights (IntervalGroup).
            weights = [_signed(others.get(m, 0) * k % p, p) for m in members]
            lo, hi = lo + min(weights), hi + max(weights)
        j = lo // p
        if hi // p != j or hi - lo >= p - 1:
            return  # crosses a multiple of p, or says nothing
        tags = self._premise_tags(i) + [t for g, _, _ in groups for t in self._premise_tags(g)]
        tags += self._domain_tags(sorted(set(others) | grouped, key=self.table.name))
        onehots = [onehot for _, _, onehot in groups]

        def open_end() -> int:
            key = dict(self._premise_key(i))
            return self._open_end_entry(self._key_proof(i), key, y, j, onehots=onehots)

        if self._narrow_domain(y, lo - j * p, hi - j * p, tags, entry=open_end):
            self.integer_bound_open_ends += 1
            self._integer_bound_rounds[i] += 1

    def _open_end_entry(
        self,
        at: int,
        e: P.Poly,
        y: Var,
        j: int,
        domains: Mapping[Var, _Domain] | None = None,
        onehots: Iterable[int] = (),
    ) -> int:
        """IB's open end on the affine e = 0 (``at``'s fact), for its variable y: the log entry for y's range.

        Match by 1/c_y, for y's coefficient c_y, gives y - t = 0. The
        integer range L <= N(t) <= H of t is Interval over the ranges in
        ``domains`` (the store's, if None), and IntervalGroup for the
        members of each group whose onehot fact's entry is in ``onehots``
        (_sum_interval_entry). Reduce, with j * p <= L and H < (j + 1) * p,
        gives L - j*p <= t <= H - j*p. Rewrite with y - t = 0 moves that
        range onto y.
        """
        p = self.p
        c = pow(e[((y, 1),)], p - 2, p)
        if c != 1:
            e = P.scale(e, c, p)
            at = self.log.derive("Match", EqZero(P.freeze(e)), (at,), c=c)
        t = {m: p - v for m, v in e.items() if m != ((y, 1),)}  # e is y - t
        interval, lo, hi = self._sum_interval_entry(t, onehots, domains)
        lo, hi = lo - j * p, hi - j * p
        reduced = self.log.derive("Reduce", Range(P.freeze(t), lo, hi), (interval,), j=j)
        return self._rewrite_chain(reduced, [((y, at), Range(self._var_term(y), lo, hi))])

    def _narrow_term(
        self, term: _SumTerm, lo: int, hi: int, tags: list[str], steps: tuple[int, _IntegerSum, dict]
    ) -> bool | None:
        """Narrow the domains so that rule IB's ``term`` lies in [lo, hi]: True if any changed.

        None if no value fits (the premises contradict each other); then
        nothing is narrowed. ``steps`` holds the premise's id, its integer
        sum and the steps its narrowings share so far, for the entries of
        the new domains: a variable's range by IntBound; a group member's
        {0} by IntBoundGroup, and the one member left's {1} by OneHotLast.
        """
        if term.onehot is None:
            ((x, w),) = term.weights.items()
            # w * x in [lo, hi]: x in [lo / w, hi / w], rounded inwards
            # (with the ends swapped if w < 0).
            if w < 0:
                w, lo, hi = -w, -hi, -lo
            d = self._domains[x]
            new_lo, new_hi = max(d.lo, -(-lo // w)), min(d.hi, hi // w)  # ceil, floor
            if new_lo > new_hi:
                return None

            def bound() -> int:
                return self._int_bound_entry(*steps, term)

            changed = self._narrow_domain(x, new_lo, new_hi, tags, entry=bound)
            self.integer_bound_narrowings += changed
            return changed
        # A group term is the weight of the member that is 1: that member's
        # weight is in [lo, hi], and every other member is 0. A member
        # already 0 (its domain is {0}) is left as it is.
        can_be_on = [m for m in term.weights if self._domains[m].hi >= 1]
        fits = [m for m in can_be_on if lo <= term.weights[m] <= hi]
        if not fits:
            return None
        domains = steps[1].domains
        zeros: dict[Var, int] = {}  # member -> the entry for member in {0}, made on first need

        def zero(m: Var) -> int:
            if m not in zeros:
                if m in can_be_on:
                    zeros[m] = self._int_bound_group_entry(*steps, term, m)
                else:
                    zeros[m] = self._zero_set_entry(m, domains[m])
            return zeros[m]

        changed = False
        for m in can_be_on:
            if m not in fits:
                changed |= self._narrow_domain(m, 0, 0, tags, _SET_0, entry=lambda m=m: zero(m))
        if len(fits) == 1:

            def last() -> int:
                return self._one_hot_last_entry(term.onehot, fits[0], zero)

            changed |= self._narrow_domain(fits[0], 1, 1, tags, _SET_1, entry=last)
        self.integer_bound_narrowings += changed
        return changed

    def _int_bound_entry(self, i: int, total: _IntegerSum, shared: dict, term: _SumTerm) -> int:
        """IntBound for ``term``, w * x in premise i's integer sum ``total``: the log entry for x's range.

        IntBound reads N(e) = 0 for an e in which x's weight is positive:
        e = k * key for w > 0, -(k * key) for w < 0 (_exact_zero_entry).
        The rest r = e - |w| * x has its integer range by Interval over
        ``total``'s domains, and IntervalGroup for its groups
        (_sum_interval_entry), and IntBound gives
        max(0, ceil(-H / |w|)) <= x <= min(p - 1, floor(-L / |w|)).
        ``shared`` holds the steps the premise's narrowings share, made on
        first use.
        """
        ((x, w),) = term.weights.items()
        at, e = self._exact_zero_held(i, total, shared, 1 if w > 0 else -1)
        r = {m: c for m, c in e.items() if m != ((x, 1),)}
        rest, lo, hi = self._sum_interval_entry(r, self._onehots(total), total.domains)
        w = abs(w)
        fact = Range(self._var_term(x), max(0, -(hi // w)), min(self.p - 1, -lo // w))
        return self.log.derive("IntBound", fact, (at, rest), x=Variable(x), w=w)

    def _int_bound_group_entry(
        self, i: int, total: _IntegerSum, shared: dict, term: _SumTerm, x: Var
    ) -> int:
        """IntBoundGroup for the member x of the group ``term`` in premise i's integer sum ``total``: x in {0}.

        IntBoundGroup reads N(e) = 0 for e = k * key (_exact_zero_entry),
        the integer range L <= N(r) <= H of the rest r, e without the
        group's members (_sum_interval_entry, over ``total``'s domains),
        and the group's onehot fact. Its data "w" is the members' weights
        in e (signed values), in the onehot fact's order; x's weight w_x
        has -w_x outside [L, H]. ``shared`` holds the steps the premise's
        narrowings share, made on first use.
        """
        at, e = self._exact_zero_held(i, total, shared, 1)
        held = shared.get(("rest", term.onehot))  # the rest's integer range, which the members share
        if held is None:
            r = {m: c for m, c in e.items() if not (m and m[0][0] in term.weights)}
            others = [t.onehot for t in total.group_terms() if t is not term]
            rest, _, _ = self._sum_interval_entry(r, others, total.domains)
            xs = self.log[term.onehot].fact.xs
            held = shared["rest", term.onehot] = rest, tuple(_signed(e.get(((m, 1),), 0), self.p) for m in xs)
        rest, weights = held
        fact = InSet(self._var_term(x), _SET_0)
        return self.log.derive("IntBoundGroup", fact, (at, rest, term.onehot), w=weights)

    def _one_hot_last_entry(self, onehot: int, j: Var, zero: Callable[[Var], int]) -> int:
        """OneHotLast: x_j in {1}, from onehot(x_1, ..., x_n) (``onehot``'s fact) and x_i in {0} for each i != j.

        ``zero`` gives the log entry for x_i in {0}.
        """
        xs = self.log[onehot].fact.xs
        premises = [zero(x) for x in xs if x != j]
        return self.log.derive("OneHotLast", InSet(self._var_term(j), _SET_1), (onehot, *premises))

    def _zero_set_entry(self, x: Var, d: _Domain) -> int:
        """The log entry for x in {0}, for x's domain ``d``, which is 0 alone: its set, or Enumerate of its range [0, 0]."""
        if d.set_entry is not None:
            return d.set_entry
        return self.log.derive("Enumerate", InSet(self._var_term(x), _SET_0), (d.range_entry,))

    def _exact_zero_held(self, i: int, total: _IntegerSum, shared: dict, sign: int) -> tuple[int, P.Poly]:
        """_exact_zero_entry's N(e) = 0 for e = sign * k * key, made once per premise reading and sign (``shared``)."""
        held = shared.get(sign)
        if held is None:
            held = shared[sign] = self._exact_zero_entry(i, total, shared, sign)
        return held

    def _exact_zero_entry(
        self, i: int, total: _IntegerSum, shared: dict, sign: int
    ) -> tuple[int, P.Poly]:
        """N(e) = 0 for e = sign * k * key, premise i's key read as ``total`` reads it: the log entry and e.

        Match by k from the key = 0 gives k * key = 0 (Scaling; the key's
        own entry if k = 1), kept in ``shared`` under 0; Match by -1 then
        gives -(k * key) = 0 for sign -1. Interval over ``total``'s
        domains, and IntervalGroup for its groups (_sum_interval_entry),
        puts N(e) inside (-p, p), and ExactZero gives N(e) = 0.
        """
        p = self.p
        scaled = shared.get(0)
        if scaled is None:
            at, e = self._key_proof(i), dict(self._premise_key(i))
            if total.k != 1:
                e = P.scale(e, total.k, p)
                at = self.log.derive("Match", EqZero(P.freeze(e)), (at,), c=total.k)
            scaled = shared[0] = (at, e)
        at, e = scaled
        if sign < 0:
            e = P.scale(e, p - 1, p)
            at = self.log.derive("Match", EqZero(P.freeze(e)), (at,), c=p - 1)
        interval, _, _ = self._sum_interval_entry(e, self._onehots(total), total.domains)
        return self.log.derive("ExactZero", IntRange(P.freeze(e), 0, 0), (at, interval)), e

    @staticmethod
    def _onehots(total: _IntegerSum) -> list[int]:
        """The log entries for the onehot facts of ``total``'s groups, in its terms' order."""
        return [t.onehot for t in total.group_terms()]

    def _sum_interval_entry(
        self, e: P.Poly, onehots: Iterable[int], domains: Mapping[Var, _Domain] | None = None
    ) -> tuple[int, int, int]:
        """The integer range of the affine ``e``, read with one-hot groups: the log entry for L <= N(e) <= H, L and H.

        ``onehots`` are the log entries for the groups' onehot facts; no
        two share a member. Interval of e without the members' terms, over
        the ranges in ``domains`` (the store's, if None); then, for each
        group with a member in e, IntervalGroup adds the members' terms:
        one member is 1, so they add between their least and greatest
        weight (signed values, 0 for a member not in e). Its data "w" is
        those weights, in the onehot fact's order.
        """
        p = self.p
        groups = [(onehot, self.log[onehot].fact.xs) for onehot in onehots]
        members = {m for _, xs in groups for m in xs}
        r = {m: c for m, c in e.items() if not (m and m[0][0] in members)}
        at, lo, hi = self._interval_entry(r, domains)
        for onehot, xs in groups:
            weights = [_signed(e.get(((m, 1),), 0), p) for m in xs]
            if not any(weights):
                continue
            for m in xs:
                if ((m, 1),) in e:
                    r[((m, 1),)] = e[((m, 1),)]
            lo, hi = lo + min(weights), hi + max(weights)
            fact = IntRange(P.freeze(r), lo, hi)
            at = self.log.derive("IntervalGroup", fact, (at, onehot), w=tuple(weights))
        return at, lo, hi

    def _ib_groups(self, i: int, coeffs: dict[Var, int]) -> list[tuple[int, list[Var], int]]:
        """The one-hot groups whose members rule IB counts as one term in premise i.

        Returns [(the group's premise id, its members, the log entry for
        onehot(its members))]. A group counts if two or more of its members
        are in premise i, it is not premise i itself, and it is still a
        group when re-read now, as rule O's selector part does (unit
        weights, sum 1, every member in [0, 1]); its onehot entry is for
        the members it has now (_onehot_entry). Groups must not share
        members: the first, lowest id, is taken.
        """
        out: list[tuple[int, list[Var], int]] = []
        taken: set[Var] = set()
        for g in sorted({g for x in coeffs for g in self._group_index.get(x, ())} - {i}):
            group = self._linear(self._premise_key(g))
            if group is None or group[1] != self.p - 1 or not self._is_group(*group):
                continue
            members = sorted(group[0], key=self.table.name)
            if len(coeffs.keys() & group[0].keys()) < 2 or taken.intersection(members):
                continue
            out.append((g, members, self._onehot_entry(g, members)))
            taken.update(members)
        return out

    def _integer_sum(
        self, coeffs: dict[Var, int], c0: int, groups: list[tuple[int, list[Var], int]] = ()
    ) -> _IntegerSum | None:
        """The premise c0 + sum c_x * x read as an integer sum that cannot wrap around p, or None.

        Each field value is read as the integer in (-p/2, p/2) congruent to
        it (_signed), so the integer sum is congruent to the premise. Small
        coefficients may need a scaling first: x/2 + y/2 - 3 reads with
        huge integers, but times 2 it is x + y - 6. So the premise is also
        read times -1 and times the inverse of each coefficient, and the
        reading whose interval [lo, hi] is narrowest is kept, if it lies
        within (-p, p). (Ties go to the smallest multiplier, so the choice
        is deterministic.) ``groups`` holds (premise id, members, the log
        entry for their onehot fact) for each one-hot group: its members
        form one term, which lies between their least and greatest weight
        (IntervalGroup reads every member of the onehot fact). A group none
        of whose members can be 1 is a contradiction: None.
        The reading keeps its multiplier k and the domains it read, which
        the steps behind a narrowing read again, after the narrowings of
        earlier terms have changed the store.
        """
        p = self.p
        grouped = {m for _, members, _ in groups for m in members}
        domains = {x: self._domains[x] for x in (*coeffs, *grouped)}
        if any(all(domains[m].hi < 1 for m in members) for _, members, _ in groups):
            return None
        best = None
        for k in sorted({1, p - 1} | {pow(c, p - 2, p) for c in coeffs.values()}):
            terms = []
            for x, c in coeffs.items():
                if x not in grouped:
                    w, d = _signed(c * k % p, p), domains[x]
                    ends = (w * d.lo, w * d.hi)
                    terms.append(_SumTerm({x: w}, None, min(ends), max(ends)))
            for _, members, onehot in groups:
                weights = {m: _signed(coeffs.get(m, 0) * k % p, p) for m in members}
                ws = weights.values()
                terms.append(_SumTerm(weights, onehot, min(ws), max(ws)))
            const = _signed(c0 * k % p, p)
            lo = const + sum(t.lo for t in terms)
            hi = const + sum(t.hi for t in terms)
            if -p < lo and hi < p and (best is None or hi - lo < best.hi - best.lo):
                best = _IntegerSum(const, terms, lo, hi, k, domains)
        return best

    def _rule_s_pins(self, i: int) -> None:
        """Rule S' on premise i, whose variables are all ranged: pin the one-variable terms.

        Premise: i reads  sum_i c_i * a_i  +  sum_j c_j * L_j^2  with no
        other term (_nonneg_terms), and its integer value cannot reach p
        (_no_wrap_terms). As in rule S with G = 1, every term is then 0.
        Conclusions, through _narrow_domain only: a_i = 0, and x = -t/w for
        an L_j = w*x + t over one variable. An L_j over several variables is
        an equation, which no domain holds: rule S proves it as a query, and
        it enters Sol only as a checked equation (see _square_equations).
        Tags: the premise and the domains of all its variables. Each pin's
        set rests on NoWrap with G = 1 and Roots (_no_wrap_pin_entry).
        """
        k = self._premise_key(i)
        terms = self._nonneg_terms(dict(k)) if k else None
        if terms is None:
            return
        linear, squares = terms
        if not squares and len(linear) < 2:
            return  # one variable: rule D's
        if self._no_wrap_terms(linear, squares):
            return
        term_vars = self._term_vars(linear, squares)
        tags = self._premise_tags(i) + self._domain_tags(sorted(term_vars))
        # The domains the bound read, before the pins below narrow them, and
        # NoWrap's premises and data, which the pins share.
        domains = {v: self._domains[v] for v in term_vars}
        shared: list = []

        def pin(ti: int) -> Callable[[], int]:
            return lambda: self._no_wrap_pin_entry(i, linear, squares, domains, shared, ti)

        xs = sorted(linear)
        for v in linear:
            self.nowrap_pins += self._narrow_domain(v, 0, 0, tags, _SET_0, entry=pin(xs.index(v)))
        for j, (_, w, t) in enumerate(squares):
            if len(w) == 1:
                ((x, wx),) = w.items()
                value = -t * pow(wx, self.p - 2, self.p) % self.p
                entry = pin(len(xs) + j)
                self.nowrap_pins += self._narrow_domain(
                    x, value, value, tags, frozenset((value,)), entry=entry
                )

    def _no_wrap_pin_entry(
        self,
        i: int,
        linear: dict,
        squares: list,
        domains: dict[Var, _Domain],
        shared: list,
        ti: int,
    ) -> int:
        """Rule S' on premise i: the log entry for x in {v}, from its sum's term T over one variable x.

        Premise i's key is the sum S with terms ``linear`` and ``squares``;
        T is the ti-th of its a_i (by id), then of its squares' forms. With
        the scaling s and pivots of the least bound over ``domains``: Match
        by s, if s != 1, gives s * S = 0 from the key = 0; NoWrap with G = 1
        gives T = 0; Roots gives T's root. ``shared`` keeps NoWrap's
        premises, its data and the terms, made by the premise's first pin.
        """
        p = self.p
        if not shared:
            s, picks, bound = self._no_wrap_witness(linear, squares, domains)
            forms = self._no_wrap_forms(picks)
            at = self._key_proof(i)
            if s != 1:
                e = P.scale(dict(self._premise_key(i)), s, p)
                at = self.log.derive("Match", EqZero(P.freeze(e)), (at,), c=s)
            one = P.const(1, p)
            premises, data = self._no_wrap_premises(at, linear, picks, forms, s, bound, one, domains)
            shared.extend((premises, data, [P.var_poly(x) for x in sorted(linear)] + forms))
        premises, data, terms = shared
        term = terms[ti]
        at = self.log.derive("NoWrap", EqZero(P.freeze(term)), premises, T=ti, **data)
        ((m, a),) = ((m, c) for m, c in term.items() if m)
        ((x, _),) = m
        b = term.get((), 0)
        root = frozenset((-b * pow(a, p - 2, p) % p,))
        return self.log.derive("Roots", InSet(self._var_term(x), root), (at,), c=1, factors=((a, b),))

    def _square_equations(self, i: int, tag: str) -> list[tuple[str, Expr, str]]:
        """Candidate equations x = t from premise i's squares over several variables.

        For each L_j = w.x + t of the premise's reading, L_j solved for one
        variable. Proposals only, for add_solved_all: each is used only once
        rule S proves x - t, which is where the no-wrap bound is checked.
        """
        k = self._premise_key(i)
        terms = self._nonneg_terms(dict(k)) if k else None
        out = []
        for _, w, t in terms[1] if terms else ():
            if len(w) < 2:
                continue
            x = max(w, key=self.table.name)
            inv = pow(w[x], self.p - 2, self.p)
            rhs = P.const(-t * inv, self.p)
            for v, c in w.items():
                if v != x:
                    rhs[((v, 1),)] = -c * inv % self.p
            name = self.table.name(x)
            out.append((name, self._poly_expr(rhs), f"{tag}: {name}"))
        return out

    def _nonneg_terms(self, a: P.Poly) -> tuple[dict, list] | None:
        """Read ``a`` as  sum c_i * a_i + sum c_j * (w_j . x + t_j)^2, or None.

        Returns ({a_i: c_i}, [(pivot coefficients {x: c_j for that pivot}, w_j, t_j)]):
        field values only; which integers represent them is _no_wrap_terms's
        business. The variables joined by a product x*y form one square, and
        a variable in no degree-2 term is a linear term. Each square is
        checked coefficient by coefficient, so the reading is exact:
        c * (w.x + t)^2 = c * sum w_x w_y x y + 2 c t * sum w_x x + c t^2,
        with w normalised to 1 at a pivot. The constant term must be the sum
        of the c_j * t_j^2. A square is returned once per pivot (c and w
        differ by the pivot's weight), for the bound to pick from.
        """
        p = self.p
        diag: dict[Var, int] = {}
        cross: dict[frozenset, int] = {}
        lin: dict[Var, int] = {}
        c0 = 0
        for m, c in a.items():
            if m == ():
                c0 = c
            elif len(m) == 1 and m[0][1] == 1:
                lin[m[0][0]] = c
            elif len(m) == 1 and m[0][1] == 2:
                diag[m[0][0]] = c
            elif len(m) == 2 and m[0][1] == m[1][1] == 1:
                cross[frozenset((m[0][0], m[1][0]))] = c
            else:
                return None
        # Components of the variables that occur in degree-2 terms.
        comp = {v: v for v in diag}
        for pair in cross:
            if not pair <= diag.keys():
                return None  # x*y without x^2 and y^2: no square

        def find(v: Var) -> Var:
            while comp[v] != v:
                comp[v] = comp[comp[v]]
                v = comp[v]
            return v

        for pair in cross:
            x, y = pair
            comp[find(x)] = find(y)
        groups: dict[Var, list[Var]] = defaultdict(list)
        for v in diag:
            groups[find(v)].append(v)
        half = pow(2, p - 2, p)
        squares, const = [], 0
        for members in groups.values():
            readings = {}
            for u in members:  # u as the pivot: w_u = 1, c = the coefficient of u^2
                c = diag[u]
                c_inv = pow(c, p - 2, p)
                w = {u: 1}
                for v in members:
                    if v != u:
                        w[v] = cross.get(frozenset((u, v)), 0) * half * c_inv % p
                t = lin.get(u, 0) * half * c_inv % p
                ok = all(diag[v] == c * w[v] * w[v] % p for v in members)
                ok = ok and all(lin.get(v, 0) == 2 * c * t * w[v] % p for v in members)
                ok = ok and all(
                    cross.get(frozenset((x, y)), 0) == 2 * c * w[x] * w[y] % p
                    for j, x in enumerate(members)
                    for y in members[j + 1 :]
                )
                if not ok:
                    return None
                readings[u] = (c, w, t)
            c, w, t = readings[members[0]]
            const = (const + c * t * t) % p
            squares.append((readings, w, t))
        if const != c0:
            return None
        linear = {v: c for v, c in lin.items() if v not in diag}
        return linear, squares

    def _no_wrap_terms(self, linear: dict, squares: list) -> tuple[str, str] | None:
        """(kind, message) saying why the sum of the terms might reach p, or None.

        Every variable needs a range, or the sum could be anything. Then, for
        some unit multiple k (any k*s has the same zeros): a linear term
        counts (k * c_i mod p) * hi_i, and a square, for its best pivot,
        (k * c mod p) * M^2, where M is the largest |w.x + t| over the ranges
        with w and t as signed integers in (-p/2, p/2). These integers are
        congruent to the field values, so the integer sum is congruent to k
        times the sum, and each of its terms is non-negative. If the total
        stays below p, "sum = 0 mod p" means the integer sum is 0, so every
        term is 0. Making the sum monic alone can hide a small one: 2a + 3b
        becomes a + (3/2)b, and 3/2 is huge in F_p. So k is tried among 1,
        -1 and the inverse of each coefficient, and the smallest total kept.
        """
        p = self.p
        missing = [
            self.table.name(v)
            for v in self._term_vars(linear, squares)
            if v not in self._domains
        ]
        if missing:
            return "nowrap-missing-range", f"no range for {', '.join(sorted(missing))}"

        def signed(c: int) -> int:
            return c - p if c > p // 2 else c

        sized = []  # per square: [(c, M^2)] per pivot
        for readings, _, _ in squares:
            options = []
            for c, w, t in readings.values():
                lo = hi = signed(t)
                for v, wv in w.items():
                    d, wv = self._domains[v], signed(wv)
                    lo += wv * (d.lo if wv > 0 else d.hi)
                    hi += wv * (d.hi if wv > 0 else d.lo)
                options.append((c, max(abs(lo), abs(hi)) ** 2))
            sized.append(options)
        coeffs = list(linear.values()) + [c for options in sized for c, _ in options]
        bound = min(
            sum(c * k % p * self._domains[v].hi for v, c in linear.items())
            + sum(min(c * k % p * m2 for c, m2 in options) for options in sized)
            for k in {1, p - 1} | {pow(c, p - 2, p) for c in coeffs}
        )
        if bound >= p:
            return "nowrap-bound", f"the sum can reach {bound} >= p"
        return None

    def _rule_o(self, i: int) -> None:
        """Rule O on premise i, whose variables are all in [0, 1]: group part, then selector part.

        Group part: the premise reads x_1 + ... + x_n - c with unit weights
        and c in {0, 1}. Side condition: n < p, true as a key has at most
        max_terms terms and the constructor requires max_terms < p; so the
        integer sum, in [0, n], is c. Conclusion: with c = 0 every x_i is 0;
        with n = 1, x_1 = 1; otherwise exactly one x_i is 1, and the premise
        is recorded as a group for the selector part. Tags: the premise and
        the members' domains. The entries: with one member, Roots of the
        key x_1 - c; with c = 0, NoWrap (G = 1) gives each x_i = 0 and
        Roots x_i in {0}; a group's onehot fact is OneHotSum, made again
        whenever its members change (_onehot_entry).
        """
        lin = self._linear(self._premise_key(i))
        if lin is None or not lin[0]:
            return
        w, c0 = lin
        if self._is_group(w, c0):
            tags = self._premise_tags(i) + self._domain_tags(w)
            if len(w) == 1:  # the one member left is c
                (x,) = w
                value = frozenset((-c0 % self.p,))
                self._narrow_domain(
                    x, min(value), max(value), tags, value, entry=lambda: self._key_roots_entry(i, x)
                )
            elif c0 == 0:  # no member is on
                # The domains NoWrap's bound read, before the pins below narrow
                # them, and its premises and data, which the pins share.
                domains = {x: self._domains[x] for x in w}
                shared: list = []

                def pin(ti: int) -> Callable[[], int]:
                    return lambda: self._no_wrap_pin_entry(i, w, [], domains, shared, ti)

                xs = sorted(w)
                for x in w:
                    self._narrow_domain(x, 0, 0, tags, _SET_0, entry=pin(xs.index(x)))
            else:
                # Every member, also one a solved equation has swapped in
                # since the last look.
                new = [x for x in w if i not in self._group_index[x]]
                for x in new:
                    self._group_index[x].add(i)
                self._onehot_entry(i, w)
                self._requeue_premises_of(new)  # their selectors can use this group now
        self._rule_o_selector(i, w, c0)

    def _key_roots_entry(self, i: int, x: Var) -> int:
        """Roots of premise i's key x + b = 0 (its key = 0's entry): the log entry for x in {-b}."""
        key = self._premise_key(i)
        b = dict(key).get((), 0)
        fact = InSet(self._var_term(x), frozenset((-b % self.p,)))
        return self.log.derive("Roots", fact, (self._key_proof(i),), c=1, factors=((1, b),))

    def _onehot_entry(self, g: int, members: Iterable[Var]) -> int:
        """The log entry for onehot(``members``), the members group g's premise has now: g's group record.

        Made again if the record is for other members (a member left, or a
        solved equation swapped one in). OneHotSum reads the key
        x_1 + ... + x_n - 1 = 0 and each member's range, which Weaken
        widens to [0, 1] if it is narrower.
        """
        xs = tuple(sorted(members))
        entry = self._group_entry.get(g)
        if entry is not None and self.log[entry].fact.xs == xs:
            return entry
        ranges = []
        for x in xs:
            d = self._domains[x]
            r = d.range_entry
            if (d.lo, d.hi) != (0, 1):
                r = self.log.derive("Weaken", Range(self._var_term(x), 0, 1), (r,))
            ranges.append(r)
        entry = self._group_entry[g] = self.log.derive("OneHotSum", OneHot(xs), (self._key_proof(g), *ranges))
        return entry

    def _vars_now(self, i: int) -> set[Var]:
        """The variables premise i mentions under the solved equations.

        Read off the syntax, unless a solved variable can have removed one: a
        gate solved to 0 removes what it gates (f*y with f := 0), and a solved
        value can cancel a variable (y + x - a - 3 with x := a). Then they
        are read off the premise's key.
        """
        for v in self._premises[i].vars:
            value = self._solved.get(v)
            if value is not None and (not value or any(value)):  # 0, or not a constant
                return self._vars_from_key(i)
        return self._vars_from_syntax(i)

    def _rule_d(self, i: int, x: Var) -> None:
        """Rule D: premise i, under the solved equations, mentions only x.

        Premise: each top-level factor, as written and reduced under the
        solved equations, is a nonzero constant or a*x + b; failing that, the
        key is x - c or x^2 - x. Conclusion: x is one of the roots. Side
        condition: none, as F_p has no zero divisors. Tags: the premise and
        the solved equations that rewrite it. The constants and one_hot
        switches say which conclusions are used.
        """
        roots = self._factor_roots(i, x)
        if roots is not None:
            factored = None  # the factors as written (_root_factors)
        else:
            # Not linear factors as written (x*x - x, or a cancellation): the key.
            k = self._premise_key(i)
            pin = self._as_pin(k)
            if pin is not None and pin[0] == x:
                roots = (pin[1] % self.p,)
                factored = [(1, -pin[1] % self.p)]  # the key is x - c
            elif self._boolean_var(k) == x:
                roots = (0, 1)
                factored = [(1, 0), (1, self.p - 1)]  # the key is x^2 - x
            else:
                return
        # With constants off, one value is still used for a variable in
        # [0, 1]: that is what rule O decided from such a premise.
        if len(roots) == 1:
            if not (self._use_constants or self._use_one_hot and self._in_01(x)):
                return
        elif not self._use_one_hot:
            return
        values = frozenset(roots)
        tags = self._premise_tags(i)

        def roots_entry() -> int:
            # The reading is c * prod (a_j * x + b_j): from the factors as
            # written, or lead * the key.
            if factored is None:
                c, factors = self._root_factors(i)
            else:
                c, factors = self._premises[i].lead, factored
            fact = InSet(self._var_term(x), values)
            reading = self._premise_reading(i)
            return self.log.derive("Roots", fact, (reading,), c=c, factors=tuple(factors))

        if self._narrow_domain(
            x, min(values), max(values), tags, values, entry=roots_entry
        ) and len(roots) == 1:
            self._pinned_by_constant.add(x)  # counted as a constant, not a one-hot pin

    def _root_factors(self, i: int) -> tuple[int, list[tuple[int, int]]]:
        """Premise i's factors as written, read now, as Roots states them: c and each (a, b) of a*x + b.

        For a premise _factor_roots read: each factor is a nonzero constant
        (into c) or a*x + b.
        """
        prem = self._premises[i]
        c, factors = 1, []
        for fi in range(len(prem.factors)):
            f = self._factor_poly(prem, fi)
            if f.keys() <= {()}:
                c = c * f[()] % self.p
            else:
                (lin,) = (m for m in f if m)
                factors.append((f[lin], f.get((), 0)))
        return c, factors

    def _rule_d_nonzero(self, i: int) -> None:
        """Rule D for premise i over several variables, once its nonzero factors are dropped.

        Premise: i's top-level factors, as written and reduced under the
        solved equations. A factor is known nonzero if it is a nonzero
        constant, its key is in the nonzero index, or its interval excludes
        0. If every other factor is a*x + b in one variable x, then x is one
        of their roots, as F_p has no zero divisors. Tags: the premise, the
        nonzero assumptions and the domains the dropped factors rest on.
        Only in forks (a cost policy, see the module docstring). The set
        rests on Cancel by each dropped factor that is not a constant, then
        Roots (_roots_after_cancel).
        """
        self._premise_factors(i)
        prem = self._drop_stale(self._premises[i])
        nonzero = self._nonzero_keys()
        dropped: list[str] = []
        kept: list[P.Poly] = []
        why: list[tuple[int, _NonzeroRead | _ByInterval, tuple]] = []
        polys = []
        for fi in range(len(prem.factors)):
            f = self._factor_poly(prem, fi)
            if not f:
                return  # 0 (the premise says nothing) or too big
            polys.append(f)
            if f.keys() <= {()}:
                continue  # a nonzero constant
            read = nonzero.get(P.zkey(f, self.p))
            if read is not None:
                dropped += read.tags
                why.append((fi, read, self._solved_values(P.variables_of(read.e))))
                continue
            iv = self._interval_of(f)
            if iv is not None and iv[0] >= 1:
                dropped += self._domain_tags(iv[2])
                why.append((fi, _ByInterval(iv[2], 1, {v: self._domains[v] for v in iv[2]}), ()))
                continue
            kept.append(f)
        if not dropped or not kept:
            return  # nothing dropped: rule D's or no rule's; all dropped: no model
        reading = self._premise_now(i)
        self._narrow_to_roots(
            kept, self._premise_tags(i) + dropped, lambda: self._cancelled(reading, polys, why)
        )

    def _narrow_to_roots(
        self, kept: list[P.Poly], tags: list[str], cancelled: Callable[[], tuple[int, list[P.Poly]]]
    ) -> bool:
        """x is a root of one of ``kept``, if each is a*x + b in the same x: narrow x to those roots.

        The caller has shown that the product of ``kept`` is 0 (rule D's fork
        reading, rule NZ'); F_p has no zero divisors. A single root pins x
        (with rule D's constants policy), several make a finite set (with the
        one-hot policy). True if x's domain changed. ``cancelled`` makes
        the log entry for F = 0, F the product of ``kept`` and of nonzero
        constants, and gives it with F's factors; Roots reads it.
        """
        xs = set().union(*(P.variables_of(f) for f in kept))
        if len(xs) != 1:
            return False
        (x,) = xs
        lin = ((x, 1),)
        roots = set()
        for f in kept:
            if not f.keys() <= {(), lin}:
                return False
            roots.add(-f.get((), 0) * pow(f[lin], self.p - 2, self.p) % self.p)
        if len(roots) == 1:
            if not (self._use_constants or self._use_one_hot and self._in_01(x)):
                return False
        elif not self._use_one_hot:
            return False
        values = frozenset(roots)

        def roots_entry() -> int:
            at, factors = cancelled()
            c, linear = 1, []
            for f in factors:
                if f.keys() <= {()}:
                    c = c * f[()] % self.p
                else:
                    linear.append((f[lin], f.get((), 0)))
            fact = InSet(self._var_term(x), values)
            return self.log.derive("Roots", fact, (at,), c=c, factors=tuple(linear))

        changed = self._narrow_domain(x, min(values), max(values), tags, values, entry=roots_entry)
        if changed and len(roots) == 1:
            self._pinned_by_constant.add(x)
        return changed

    # ------------------------------------------------------------ rules NZ and NZ'

    def _nonzero_split(self, i: int) -> _NonzeroSplit | None:
        """Premise i's top-level factors, split into the kept ones and the ones known nonzero.

        A factor (read under the solved equations) is known nonzero if it is
        a nonzero constant, if it is in the nonzero index, or if its interval
        holds no multiple of p (_nonzero_by_interval). Outside forks only a
        factor whose variables are all ranged is expanded and tested, as an
        interval needs, and as every entry NZ' itself made has; in a fork, any
        factor, as its assumptions may mention unranged variables. Reads the
        store and changes nothing. None if the premise is not a product of
        two or more factors, says nothing (a factor is 0), or has no factor
        other than a constant known nonzero.
        """
        factors = self._premise_factors(i)
        if len(factors) < 2:
            return None
        prem = self._drop_stale(self._premises[i])
        in_fork = self._in_fork()
        index: dict[P.Key, _NonzeroRead] | None = None  # read on first need
        kept: list[int] = []
        basis: list[str] = []  # what the dropped factors being nonzero rests on
        proved: list[tuple[P.Poly, P.Key, tuple[str, ...], _ByInterval]] = []  # by their interval
        ranged: list[Var] = []  # the variables those intervals read
        nonzero: list[tuple[int, _NonzeroRead | _ByInterval]] = []  # dropped, other than constants
        for fi in range(len(factors)):
            vs = self._vars_under_solved(prem.factor_vars[fi])
            if not in_fork and not all(v in self._domains for v in vs):
                kept.append(fi)
                continue
            f = self._factor_poly(prem, fi)
            if f is None:  # too big
                kept.append(fi)
                continue
            if not f:
                return None  # 0: the premise says nothing
            if f.keys() <= {()}:
                continue  # a nonzero constant
            k = P.zkey(f, self.p)
            if index is None:
                index = self._nonzero_keys()
            why: _NonzeroRead | _ByInterval | None = index.get(k)
            if why is not None:
                tags = why.tags
            else:
                why = self._nonzero_by_interval(f)
                if why is None:
                    kept.append(fi)
                    continue
                tags = tuple(self._domain_tags(why.used))
                proved.append((f, k, tags, why))
                ranged += why.used
            nonzero.append((fi, why))
            basis += tags
        if not nonzero:
            return None
        return _NonzeroSplit(tuple(kept), tuple(dict.fromkeys(basis)), proved, ranged, nonzero)

    def _kept_poly(self, i: int, kept: tuple[int, ...]) -> P.Poly | None:
        """The product of premise i's factors at ``kept``, under the solved equations; None if too big."""
        prem = self._drop_stale(self._premises[i])
        if kept not in prem.kept:
            g = P.const(1, self.p)
            try:
                for fi in kept:
                    f = self._factor_poly(prem, fi)
                    if f is None:
                        g = None
                        break
                    g = P.mul(g, f, self.p, self.max_terms)
            except P.ExpansionLimit:
                g = None
            prem.kept[kept] = g
        return prem.kept[kept]

    def _rule_nz(self, k: P.Key) -> Verdict:
        """Rule NZ: q is, up to a constant, a premise's product once its nonzero factors are dropped.

        Uses: premise i, read as F_1 * ... * F_n = 0 under the solved
        equations, the nonzero index and the ranges (_nonzero_split). If the
        factors other than those known nonzero multiply to c * q for a
        constant c != 0, then q = 0: F_p has no zero divisors. Changes the
        store: nothing; it answers q. It checks rule NZ''s proposals
        (_rule_nz_prime) as it checks any equation. Its proof (pending,
        _cancel_entry): the premise's reading, one Cancel for each dropped
        factor that is not a constant, then Match to q's key.
        Example: (a - f) * (f + 256 - a) = 0 with a and f in [0, 255]:
        f + 256 - a lies in [1, 511], so a - f = 0 holds.
        """
        if P.is_constant(k):
            return Unknown("NZ: constant")
        kv = P.key_vars(k)
        # The kept factors mention every variable of k, so the premise does
        # (short of a cancellation): looking up the rarest one is enough.
        # Ties by name, so the premise found (and the verdict's tags) do not
        # depend on the order in which variables were interned.
        v = min(kv, key=lambda x: (len(self._coi_premise_ids(x)), self.table.name(x)))
        for i in self._coi_premise_ids(v):
            # The premise's factors, as NZ' reads them: one too big to expand
            # whole is still a candidate, so NZ checks what NZ' proposes.
            self._premise_factors(i)
            if not kv <= self._vars_under_solved(self._premises[i].written_vars):
                continue
            split = self._nonzero_split(i)
            if split is None or not split.kept:
                continue  # nothing dropped, or every factor nonzero: no model, use nothing
            g = self._kept_poly(i, split.kept)
            if g is None or P.zkey(g, self.p) != k:
                continue
            prem = self._premises[i]
            self.nonzero_factor_answers += 1
            polys = [self._factor_poly(prem, fi) for fi in range(len(prem.factors))]
            why = [
                (fi, w, self._solved_values(P.variables_of(w.e)) if isinstance(w, _NonzeroRead) else ())
                for fi, w in split.nonzero
            ]
            proof = _LazyProof(self._cancel_entry, self._premise_now(i), polys, why, g, k)
            return Implied(
                "nonzero-factor",
                tuple(dict.fromkeys((prem.tag, *prem.basis, *split.basis))),
                tuple(sorted({self.table.name(x) for x in split.ranged})),
                solved=self._solved_tags_of(prem.expr),
                proof=proof,
            )
        return Unknown("NZ: no premise with a nonzero cofactor")

    def _cancel_entry(
        self,
        reading: tuple[int, Expr, tuple],
        polys: list[P.Poly],
        why: list[tuple[int, _NonzeroRead | _ByInterval, tuple]],
        g: P.Poly,
        k: P.Key,
    ) -> int:
        """Rule NZ's proof of k = 0: Cancel the nonzero factors from a premise's reading, then Match.

        The arguments up to ``why`` are _cancelled's. Cancel by each
        dropped factor leaves the product F of the other factors: the kept
        ones, whose product is g with zero key k, and the constants. Match
        gives k = 0, as k is F divided by its constants and g's leading
        coefficient.
        """
        p = self.p
        at, left = self._cancelled(reading, polys, why)
        c = g[k[0][0]]
        for f in left:
            if f.keys() <= {()}:
                c = c * f[()] % p
        if self.log[at].fact == EqZero(k):
            return at
        return self.log.derive("Match", EqZero(k), (at,), c=pow(c, p - 2, p))

    def _cancelled(
        self,
        reading: tuple[int, Expr, tuple],
        polys: list[P.Poly],
        why: list[tuple[int, _NonzeroRead | _ByInterval, tuple]],
    ) -> tuple[int, list[P.Poly]]:
        """From a premise's reading, a product of factors = 0, Cancel by its nonzero factors: the log entry and the factors left.

        ``reading`` is the premise's entry, expression and solved values
        (_read_under), and ``polys`` its factors under those values, whose
        product the reading is. ``why`` holds, for each dropped factor that
        is not a constant, its position, why it is nonzero and the solved
        values that was read under (_nonzero_entry). Cancel by each, the
        last first, leaves the product of the other factors (in their
        order) = 0.
        """
        at = self._read_under(*reading)
        left = list(range(len(polys)))
        for fi, w, values in reversed(why):
            nonzero = self._nonzero_entry(polys[fi], w, values)
            left.remove(fi)
            fact = EqZero(self._product_term([polys[j] for j in left]))
            at = self.log.derive("Cancel", fact, (at, nonzero))
        return at, [polys[j] for j in left]

    def _product_term(self, polys: list[P.Poly]) -> P.Poly | Written:
        """The product of ``polys`` for a fact: the one polynomial, or the product written out."""
        if len(polys) == 1:
            return P.freeze(polys[0])
        e = self._poly_expr(polys[0])
        for f in polys[1:]:
            e = [e, "*", self._poly_expr(f)]
        return Written(e)

    def _nonzero_entry(self, f: P.Poly, why: _NonzeroRead | _ByInterval, values: tuple = ()) -> int:
        """The log entry for f != 0, for a factor f known nonzero by ``why``.

        - An entry of the nonzero index: its own entry read under
          ``values`` (the solved values it was read under, as _read_under
          takes them), then NonzeroMul by the constant c with f = c * the
          reading.
        - f's interval, which is k * f's: Interval, NonzeroInterval with
          the j of the multiples of p around it, then NonzeroMul by 1/k
          (Scaling).
        """
        p = self.p
        if isinstance(why, _ByInterval):
            kf = f if why.k == 1 else P.scale(f, why.k, p)
            at, lo, _ = self._interval_entry(kf, why.domains)
            nonzero = self.log.derive("NonzeroInterval", NonZero(P.freeze(kf)), (at,), j=lo // p)
            return self._scaled_nonzero(nonzero, f, pow(why.k, p - 2, p))
        read = self._index_reading(why, values)
        m = next(iter(f))  # f and the reading differ by a constant factor
        return self._scaled_nonzero(read, f, f[m] * pow(why.poly[m], p - 2, p) % p)

    def _index_reading(self, why: _NonzeroRead, values: tuple) -> int:
        """The log entry for an entry of the nonzero index read under ``values`` (as _read_under takes them): why.poly != 0.

        Cached per entry and equations, as several rules read one entry.
        """
        held = (why.entry, tuple(eq for _, eq, _ in values))
        read = self._nonzero_readings.get(held)
        if read is None:
            last = NonZero(P.freeze(why.poly))
            read = self._read_under(why.entry, self._poly_expr(why.e), values, NonZero, last)
            self._nonzero_readings[held] = read
        return read

    def _scaled_nonzero(self, entry: int, f: P.Poly, c: int) -> int:
        """From ``entry``, of e != 0, the log entry for f != 0 with f = c * e: NonzeroMul by c (NonzeroConst)."""
        if c == 1:
            return entry
        return self.log.derive("NonzeroMul", NonZero(P.freeze(f)), (self._nonzero_const(c), entry))

    def _full_range(self, v: Var) -> int:
        """The log entry for 0 <= v <= p - 1 (FullRange), for a variable with no range record; made once per v."""
        entry = self._full_ranges.get(v)
        if entry is None:
            fact = Range(self._var_term(v), 0, self.p - 1)
            entry = self._full_ranges[v] = self.log.derive("FullRange", fact)
        return entry

    def _nonzero_const(self, c: int) -> int:
        """The log entry for c != 0, for a nonzero constant c (NonzeroConst); made once per c."""
        entry = self._nonzero_consts.get(c)
        if entry is None:
            fact = NonZero(P.freeze(P.const(c, self.p)))
            entry = self._nonzero_consts[c] = self.log.derive("NonzeroConst", fact)
        return entry

    def _interval_entry(
        self, e: P.Poly, domains: Mapping[Var, _Domain] | None = None
    ) -> tuple[int, int, int]:
        """Interval of the affine ``e``: the log entry for L <= N(e) <= H, and L and H.

        Its premises are the ranges of e's variables, in the order they
        occur in e (frozen): each one's range record in ``domains`` (the
        store's, if None), or FullRange for a variable with none. Each
        coefficient counts as its signed value.
        """
        p = self.p
        doms = self._domains if domains is None else domains
        fe = P.freeze(e)
        lo_sum = hi_sum = 0
        premises = []
        for m, c in fe:
            w = _signed(c, p)
            if not m:
                lo_sum += w
                hi_sum += w
                continue
            ((x, _),) = m
            d = doms.get(x)
            if d is None:
                lo, hi = 0, p - 1
                premises.append(self._full_range(x))
            else:
                lo, hi = d.lo, d.hi
                premises.append(d.range_entry)
            lo_sum += min(w * lo, w * hi)
            hi_sum += max(w * lo, w * hi)
        entry = self.log.derive("Interval", IntRange(fe, lo_sum, hi_sum), premises)
        return entry, lo_sum, hi_sum

    def _rule_nz_prime(self, i: int) -> None:
        """Rule NZ': drop premise i's factors known nonzero, and store what the rest says.

        Uses: premise i, read as F_1 * ... * F_n = 0 under the solved
        equations, the nonzero index and the ranges (_nonzero_split). The
        product F of the kept factors is 0, as F_p has no zero divisors.
        Changes the store:
        - each factor shown nonzero by its interval goes into the nonzero
          index, resting on those ranges: Interval, then NonzeroInterval
          (and NonzeroMul, if the interval is of a multiple of the factor);
        - if F is in one variable x and each kept factor is a*x + b, x's
          domain narrows to their roots (_narrow_to_roots, as rule D's fork
          reading), resting on the premise and on what the dropped factors
          rest on.
        If F has two or more variables, premise i becomes a candidate
        (_nz_pending) for an equation x = t solved from F. Nothing is
        proposed here: add_solved_all does that, after the caller's
        equations (_run_queue, _nz_proposals). No derived premise is
        added: rule NZ answers queries about F from premise i.
        Example: (a - f) * (f + 256 - a) = 0 with a and f in [0, 255]:
        f + 256 - a lies in [1, 511], so it goes into the index, and the
        premise becomes a candidate for f = a.
        If every factor is nonzero there is no model: counted, nothing used.
        """
        split = self._nonzero_split(i)
        if split is None:
            return
        for f, k, tags, why in split.proved:
            if k not in self._nz_index_keys:
                self._nz_index_keys.add(k)
                self._nonzero.append((f, tags, self._nonzero_entry(f, why)))
                self.nonzero_facts += 1
        if not split.kept:
            self.nonzero_factor_contradictions += 1  # every factor nonzero: no model
            return
        g = self._kept_poly(i, split.kept)
        if not g:
            return  # too big, or 0 under the solved equations: nothing new
        if len(P.variables_of(g)) == 1:
            prem = self._premises[i]
            kept = [self._factor_poly(prem, fi) for fi in split.kept]
            polys = [self._factor_poly(prem, fi) for fi in range(len(prem.factors))]
            why = [
                (fi, w, self._solved_values(P.variables_of(w.e)) if isinstance(w, _NonzeroRead) else ())
                for fi, w in split.nonzero
            ]
            reading = self._premise_now(i)
            tags = self._premise_tags(i) + list(split.basis)
            if self._narrow_to_roots(kept, tags, lambda: self._cancelled(reading, polys, why)):
                self.nonzero_factor_domains += 1
            return
        self._nz_pending.add(i)

    def _nz_proposals(self) -> Iterator[_NZEquation]:
        """Yield NZ''s equations for this reading of the premises: lossless pivots first, then lossy.

        Each candidate is read against the store as it is now (_nz_candidate),
        in premise id order. Proposing a candidate takes it out of
        _nz_pending; rejected, it comes back only when the work list reads
        its premise again (_rule_nz_prime), which takes a change. A stale
        candidate leaves too. The work list asks for the next one only after
        the last was rejected, and starts a new scan after any change.
        """
        def submit(i: int, pivot: _Pivot) -> _NZEquation:
            self._nz_pending.discard(i)
            tag = f"{self._premises[i].tag}:nz': {self.table.name(pivot.x)}"
            written = frozenset({pivot.x} | P.variables_of(pivot.t))
            return _NZEquation(pivot.x, pivot.t, tag, written, lossless=pivot.lossless)

        lossy = []
        for i in sorted(self._nz_pending):
            pivot = self._nz_candidate(i)
            if pivot is None:
                self._nz_pending.discard(i)
            elif pivot.lossless:
                yield submit(i, pivot)
            else:
                lossy.append((i, pivot))
        for i, pivot in lossy:
            yield submit(i, pivot)

    def _nz_candidate(self, i: int) -> _Pivot | None:
        """Premise i's equation for rule NZ', read against the store as it is now; None if stale.

        Stale: the premise drops no factor any more, or its kept product is
        0 or in one variable now (then the work list reads it again), or the
        product has no pivot (counted as unproposable).
        """
        split = self._nonzero_split(i)
        if split is None or not split.kept:
            return None
        g = self._kept_poly(i, split.kept)
        if not g or len(P.variables_of(g)) < 2:
            return None
        pivot = self._nz_pivot(g)
        if pivot is None:
            self.nonzero_factor_unproposable += 1
        return pivot

    def _nz_pivot(self, g: P.Poly) -> _Pivot | None:
        """The equation x = t that g = 0 gives, g = c * (x - t): x occurs in g only as c * x.

        None if no variable does. Which x is a policy, completeness only:
        a lossless replacement first (_nz_lossless); then the one whose t has
        the smallest coefficients (as signed integers), so that t stays
        readable by the range rules (a + 256*b rather than (c - a)/256); ties
        go by name, the last one, as _square_equations picks.
        """
        count: dict[Var, int] = defaultdict(int)
        for m in g:
            for v, _ in m:
                count[v] += 1
        best = None
        for x in sorted(count, key=self.table.name):
            c = g.get(((x, 1),))
            if count[x] != 1 or not c:
                continue
            inv = pow(c, self.p - 2, self.p)
            t = {m: -a * inv % self.p for m, a in g.items() if m != ((x, 1),)}
            t = {m: a for m, a in t.items() if a}
            size = max((abs(_signed(a, self.p)) for a in t.values()), default=0)
            rank = (self._nz_lossless(x, t), -size)
            if best is None or rank >= best[0]:
                best = (rank, x, t)
        if best is None:
            return None
        (lossless, _), x, t = best
        return _Pivot(x, t, lossless)

    def _nz_lossless(self, x: Var, t: P.Poly) -> bool:
        """Whether replacing x by t keeps x's domain readable by the range rules.

        Replacing x hands its domain to rule RT. RT moves it exactly when t
        is y + b or b - y and the move does not wrap (_rt_single, _rt_move);
        for any other t it puts it on a fresh name, which interval tests
        (rule NZ's, rule S's) do not read. So: lossless if x has no domain,
        if RT moves it exactly, or if t's interval over the ranges already
        lies within x's range (then x's range adds nothing). Lossy otherwise.
        """
        d = self._domains.get(x)
        if d is None:
            return True
        single = self._rt_single(t)
        if single is not None:
            return self._rt_move(d, single[1], single[2]) is not None
        iv = self._interval_of(t)
        return iv is not None and d.lo <= iv[0] and iv[1] <= d.hi

    def _nonzero_by_interval(self, f: P.Poly) -> _ByInterval | None:
        """How the interval of the affine ``f`` shows it is nonzero, or None.

        Reads k * f as an integer sum, each coefficient as a signed integer
        and each variable over its range, for k = 1, -1 and the inverse of
        each coefficient. That sum is congruent to k * f; if its interval
        [lo, hi] holds no multiple of p, k * f is not 0, and neither is f
        (k != 0). Unlike rule IB, [lo, hi] need not lie within (-p, p):
        [1, p - 1] shows f != 0, but [1, p] does not, as it holds p.
        Returns the first such k, and the variables and domains it read.
        """
        p = self.p
        coeffs: dict[Var, int] = {}
        for m, c in f.items():
            if m == ():
                continue
            if len(m) != 1 or m[0][1] != 1 or m[0][0] not in self._domains:
                return None  # not affine, or a variable without a range
            coeffs[m[0][0]] = c
        if not coeffs:
            return None
        c0 = f.get((), 0)
        for k in sorted({1, p - 1} | {pow(c, p - 2, p) for c in coeffs.values()}):
            lo = hi = _signed(c0 * k % p, p)
            for x, c in coeffs.items():
                w, d = _signed(c * k % p, p), self._domains[x]
                lo += min(w * d.lo, w * d.hi)
                hi += max(w * d.lo, w * d.hi)
            if lo % p != 0 and lo // p == hi // p:  # no multiple of p in [lo, hi]
                domains = {x: self._domains[x] for x in coeffs}
                return _ByInterval(sorted(coeffs, key=self.table.name), k, domains)
        return None

    def _factor_roots(self, i: int, x: Var) -> tuple[int, ...] | None:
        """The roots -b/a if each factor of premise i is a nonzero constant or a*x + b."""
        self._premise_factors(i)
        prem = self._drop_stale(self._premises[i])
        # From the syntax first: a factor that mentions another unsolved
        # variable still does after solving (short of a cancellation).
        for vs in prem.factor_vars:
            if any(y != x and y not in self._solved for y in vs):
                return None
        lin = ((x, 1),)
        roots = set()
        for fi in range(len(prem.factors)):
            f = self._factor_poly(prem, fi)
            if not f:
                return None  # 0, so the premise says nothing (or too big)
            if f.keys() <= {()}:
                continue  # a nonzero constant
            if not f.keys() <= {(), lin}:
                return None
            roots.add(-f.get((), 0) * pow(f[lin], self.p - 2, self.p) % self.p)
        return tuple(sorted(roots)) or None  # no linear factor: never 0

    def _rule_o_selector(self, i: int, w: dict[Var, int], c0: int) -> None:
        """Rule O, selector part: premise i reads c0 + sum w_x * x over members of a group.

        Premises: i, and a group g, re-read now (unit weights, sum 1, every
        member in [0, 1]), with every variable of i a member. Exactly one
        member j is 1 and the rest are 0, so i reads c0 + w_j = 0.
        Conclusion: every member whose weight (0 if absent) is not -c0 is 0;
        if one member is left, it is 1. None left: the premises contradict
        each other, and nothing is used. Tags: i, g and the members' domains.
        The entries: OneHotSelect from g's onehot fact (_onehot_entry) and
        i's key gives each such member's {0}, and OneHotLast from those the
        last member's {1}.
        """
        groups = set.intersection(*(self._group_index.get(x, set()) for x in w))
        for g in sorted(groups - {i}):
            # Re-read the group: pins since it was found may have changed it.
            group = self._linear(self._premise_key(g))
            if group is None or group[1] != self.p - 1 or not self._is_group(*group):
                continue
            members = group[0]
            if not w.keys() <= members.keys():
                continue
            on = [x for x in members if w.get(x, 0) == -c0 % self.p]
            if not on:
                continue  # the premises contradict each other: use nothing
            tags = self._premise_tags(i) + self._premise_tags(g)
            tags += self._domain_tags(members)
            self._select(i, w, c0, members, self._onehot_entry(g, members), on, tags)

    def _select(
        self,
        i: int,
        w: dict[Var, int],
        c0: int,
        members: Iterable[Var],
        onehot: int,
        on: list[Var],
        tags: list[str],
    ) -> None:
        """The selector part's narrowings, for premise i and a group's ``members``, in that order.

        ``onehot`` is the log entry for onehot(``members``). Every member
        not in ``on`` (those whose weight w_x is -c0) gets {0} by
        OneHotSelect; if one member is left, it gets {1} by OneHotLast,
        which reads those {0} entries.
        """
        zeros: dict[Var, int] = {}  # member -> the entry for member in {0}, made on first need

        def zero(x: Var) -> int:
            if x not in zeros:
                zeros[x] = self._one_hot_select_entry(onehot, i, w, c0, x)
            return zeros[x]

        for x in members:
            if x not in on:
                self._narrow_domain(x, 0, 0, tags, _SET_0, entry=lambda x=x: zero(x))
        if len(on) == 1:

            def last() -> int:
                return self._one_hot_last_entry(onehot, on[0], zero)

            self._narrow_domain(on[0], 1, 1, tags, _SET_1, entry=last)

    def _one_hot_select_entry(self, onehot: int, i: int, w: dict[Var, int], c0: int, x: Var) -> int:
        """OneHotSelect: x in {0}, from onehot(x_1, ..., x_n) (``onehot``'s fact) and premise i's key c0 + sum w_x * x = 0.

        Its data: "c0", and "w" the members' weights in the key (0 for a
        member not in it), in the onehot fact's order; x's is not -c0.
        """
        xs = self.log[onehot].fact.xs
        weights = tuple(w.get(m, 0) for m in xs)
        fact = InSet(self._var_term(x), _SET_0)
        return self.log.derive("OneHotSelect", fact, (onehot, self._key_proof(i)), c0=c0, w=weights)

    def _is_group(self, w: dict[Var, int], c0: int) -> bool:
        """Unit weights, constant 0 or -1 (a sum of 0 or 1), every member in [0, 1]."""
        return (
            set(w.values()) == {1}
            and c0 in (0, self.p - 1)
            and all(self._in_01(x) for x in w)
        )

    def _in_01(self, v: Var) -> bool:
        return v in self._domains and self._domains[v].hi <= 1

    def _premise_tags(self, i: int) -> list[str]:
        """Premise i's tag, what it rests on, and the solved equations that rewrite it."""
        prem = self._premises[i]
        return [prem.tag, *prem.basis, *self._solved_tags(prem.vars)]

    def _domain_tags(self, vs: Iterable[Var]) -> list[str]:
        return [t for v in vs for t in self._domains[v].tags]

    def _boolean_var(self, k: P.Key | None) -> Var | None:
        """x if the key is x^2 - x, else None."""
        if not k or len(k) != 2 or len(k[0][0]) != 1:
            return None
        x, e = k[0][0][0]
        return x if e == 2 and k == ((((x, 2),), 1), (((x, 1),), self.p - 1)) else None

    @staticmethod
    def _linear(k: P.Key | None) -> tuple[dict[Var, int], int] | None:
        """({x: c_x}, c_0) if the key is c_0 + sum c_x * x, else None."""
        if not k:
            return None
        coeffs, c0 = {}, 0
        for m, c in k:
            if m == ():
                c0 = c
            elif len(m) == 1 and m[0][1] == 1:
                coeffs[m[0][0]] = c
            else:
                return None
        return coeffs, c0

    def _vars_from_syntax(self, i: int) -> set[Var]:
        """The variables premise i can mention under the solved equations."""
        return self._vars_under_solved(self._premises[i].vars)

    def _vars_under_solved(self, vs: Iterable[Var]) -> set[Var]:
        """``vs``, with each solved variable replaced by the variables of its value."""
        out = set()
        for v in vs:
            value = self._solved.get(v)
            if value is None:
                out.add(v)
            else:
                out |= P.variables_of(value)
        return out

    # ------------------------------------------------------------ rule C

    def _starts_search(self, x: Var) -> bool:
        """The policy: an equation about x starts a search if x has case_split_trigger values."""
        d = self._domains.get(x)
        return d is not None and d.values is not None and len(d.values) == self.case_split_trigger

    def _finite(self, v: Var) -> bool:
        """v's domain is a finite set of values: v can be in a group."""
        d = self._domains.get(v)
        return d is not None and d.values is not None

    def _rule_c(self, x: Var) -> bool:
        """Rule C: pin each variable of x's group that has one value in every solution.

        Premises: the coupling premises Q, as rewritten, and the sets of
        their variables. Every model, restricted to the variables of Q, is a
        solution of Q over those sets, and fixed_values gives x = v only if
        every solution has x = v. Conclusion: x = v, tagged with Q and the
        sets. No solution: the premises contradict each other; counted, and
        nothing is used. True if it pinned any; they wait in _new_pins to
        be substituted. Each w in {v} rests on Cases over the solutions
        (_fixed_entry), then the set line of Narrow.
        """
        start = time.perf_counter()
        try:
            group = self._rule_c_group(x)
            if group is None:
                return False
            dom, coupling = group
            self.case_splits += 1
            # Ties in the search order go by name: Var ids depend on the order
            # columns were interned.
            domains = {w: tuple(dom[w]) for w in sorted(dom, key=self.table.name)}
            keys = [self._premise_key(i) for i in coupling]
            found = fixed_values(keys, domains, self.p, CASE_SPLIT_NODE_CAP)
            self.case_split_nodes += found.nodes
            if isinstance(found, NoSolution):
                self.case_split_unsat += 1  # counted, and nothing is used
                return False
            if isinstance(found, GaveUp):
                self.case_split_capped += 1  # what was proved before stays proved
            tags = [t for i in coupling for t in self._premise_tags(i)]
            tags += self._domain_tags(domains)
            held = {w: self._domains[w] for w in domains}
            made: dict = {}  # what every pin's Cases shares, made with the first
            pinned = False
            for w, v in found.values.items():
                entry = _LazyProof(self._fixed_entry, w, v, coupling, held, made)
                pinned |= self._narrow_domain(w, v, v, tags, frozenset((v,)), entry=entry)
            return pinned
        finally:
            self.case_split_seconds += time.perf_counter() - start

    def _fixed_entry(self, w: Var, v: int, coupling: list[int], held: dict[Var, _Domain], made: dict) -> int:
        """Rule C's proof of w in {v}: Cases over every solution of the coupling premises, each with w = v.

        ``held`` holds the group's variables, by name, with the domains
        the search read; ``made`` what the pins of one search share, filled
        in by the first: the solutions (all_cases), the log entries for the
        premises' keys = 0 and the Assume leaves. In each case, Roots of its
        leaf w - v = 0 gives w in {v}. A Hole if the solutions are over the
        search's cap (fixed_values may give up after proving a value) or,
        by the search never, one has w != v.
        """
        goal = InSet(self._var_term(w), frozenset((v,)))
        if not made:
            keys = [self._premise_key(i) for i in coupling]
            domains = {u: tuple(sorted(d.values)) for u, d in held.items()}
            found = all_cases(keys, domains, self.p, CASE_SPLIT_NODE_CAP)
            made["cases"] = found.cases if isinstance(found, Solutions) else None
            made["cons"] = [self._key_proof(i) for i in coupling]
            made["leaves"] = {}
        cases = made["cases"]
        if cases is None or any(a[w] != v for a in cases):
            tags = [t for i in coupling for t in self._premise_tags(i)]
            return self.log.hole(goal, "_rule_c", tags + self._domain_tags(held))
        roots: list[int] = []

        def case_proof(a: Mapping[Var, int], leaf: Callable[[Var, int], int]) -> tuple[int, dict]:
            if not roots:
                roots.append(self.log.derive("Roots", goal, (leaf(w, v),), c=1, factors=((1, -v % self.p),)))
            return roots[0], {}

        return self._cases_entry(goal, made["cons"], held, cases, case_proof, made["leaves"])

    def _cases_entry(
        self,
        goal: Fact,
        cons: list[int],
        held: Mapping[Var, _Domain],
        cases: Iterable[Mapping[Var, int]],
        case_proof: Callable[[Mapping[Var, int], Callable[[Var, int], int]], tuple[int, Mapping[Var, int]]],
        leaves: dict[tuple[Var, int], int] | None = None,
    ) -> int:
        """Cases: the log entry for ``goal``, which holds in every case of a group.

        ``cons`` are the log entries for the group's constraints e = 0, each
        e over its variables; ``held`` holds those variables V, in their
        order, with the domains whose sets the cases take their values from;
        ``cases`` holds every assignment a of a value of its set to each v
        that makes every e 0, which the entry lists in the order of the
        product of the sets (cases(V, C)). ``case_proof(a, leaf)`` gives the
        log entry for ``goal`` where V = a, and the Assume leaves it rests
        on in place of leaf(v, a(v)), by variable (a fork's own); leaf(v, c)
        is the Assume leaf v - c = 0, made once per v and c (``leaves`` holds
        those made so far, for entries that share them). The entry's
        premises: the constraints, v in its set for each v (its set record,
        or Enumerate of its range), and the case premises; it discharges,
        per case, one leaf per variable of V.
        """
        p = self.p
        vs = list(held)
        leaves = {} if leaves is None else leaves

        def leaf(v: Var, c: int) -> int:
            at = leaves.get((v, c))
            if at is None:
                fact = EqZero(self._minus(v, P.const(c, p)))
                at = leaves[(v, c)] = self.log.leaf("Assume", fact, tag=f"assume case {self.table.name(v)} = {c}")
            return at

        sets = []
        for v in vs:
            d = held[v]
            if d.set_entry is not None:
                sets.append(d.set_entry)
            else:
                fact = InSet(self._var_term(v), frozenset(range(d.lo, d.hi + 1)))
                sets.append(self.log.derive("Enumerate", fact, (d.range_entry,)))
        rows = sorted(tuple(a[v] for v in vs) for a in cases)
        proofs, gone = [], []
        for row in rows:
            a = dict(zip(vs, row, strict=True))
            at, own = case_proof(a, leaf)
            proofs.append(at)
            gone.append([own[v] if v in own else leaf(v, a[v]) for v in vs])
        data = {"vars": [Variable(v) for v in vs], "cases": [list(r) for r in rows], "discharges": gone}
        return self.log.derive("Cases", goal, (*cons, *sets, *proofs), **data)

    def _rule_h(self, e: _Equation) -> bool:
        """Rule H on each variable of equation e that has no range; True if it ranged any."""
        try:
            vs = self._vars_under_solved(e.written)
        except P.ExpansionLimit:
            return False
        ranged = False
        for y in sorted(vs, key=self.table.name):
            if y in self._domains or y in self._solved:
                continue
            if (y, self._solved_version) in self._hull_tried:
                continue
            self._hull_tried.add((y, self._solved_version))
            ranged |= self._rule_h_var(y)
        return ranged

    def _rule_h_var(self, y: Var) -> bool:
        """Rule H (case hull): a range for y, which has none, from every case of a group.

        Uses: the premises that mention y (under the solved equations) and
        otherwise only variables with a finite set or a range, at least one
        with a set; the group of those set variables (_case_group, rule
        C's: the premises that tie them, and their sets); the ranges of the
        rest. Every model, restricted to the group, is one of its cases.
        In a case, a premise with the case's values put in may read
        c0 + sum c_x * x + c_y * y = 0 with every x ranged: IB's open end
        gives y a range there (_open_end_range); several such premises give
        the intersection. If every case gives a range, y lies in their hull
        [min lo, max hi] in every model.
        Changes the store: y's domain (_narrow_domain), tagged with the
        group's premises and sets, the premises read and the domains of
        their ranged variables. A case with no range, no case at all (the
        premises contradict each other) or a search over the caps: nothing.
        The range rests on Cases over the group's cases (_hull_entry).
        Example: r - (ptr - shift(f)) / 4 = 0 with r in [0, 16383] and the
        flags f in four cases, shift 0, 1, 2, 3: ptr in [s, s + 65532] in
        each, so ptr in [0, 65535].
        """
        ids, seeds = [], set()
        for i in self._coi_premise_ids(y):
            k = self._premise_key(i)
            if not k:
                continue
            others = P.key_vars(k) - {y}
            finite = {v for v in others if self._finite(v)}
            if y in P.key_vars(k) and finite and all(v in self._domains for v in others):
                ids.append(i)
                seeds |= finite
        if not ids:
            return False
        group = self._case_group(sorted(seeds, key=self.table.name))
        if group is None:
            return False
        dom, coupling = group
        self.case_hull_tries += 1
        hull: list[int] = []  # [lo, hi] over the cases so far
        used: set[int] = set()  # premises a case read
        read: set[Var] = set()  # the ranged variables those readings used
        # Each case's values, in the group's order -> the premises that range
        # y there: (premise id, it with the case's values put in, y's range
        # lo, hi and the j that Reduce takes).
        ranged: dict[tuple[int, ...], list[tuple[int, P.Poly, int, int, int]]] = {}

        def no_range(case: dict) -> bool:
            consts = {x: P.const(v, self.p) for x, v in case.items()}
            lo, hi = 0, self.p - 1
            found = False
            mine = []
            for i in ids:
                put = P.substitute(dict(self._premise_key(i)), consts.get, self.p, self.max_terms)
                lin = self._linear(P.zkey(put, self.p))
                if lin is None or y not in lin[0]:
                    continue
                if any(x not in self._domains for x in lin[0] if x != y):
                    continue
                r = self._open_end_range(lin[0], lin[1], y)
                if r is None:
                    continue
                lo, hi, found = max(lo, r[0]), min(hi, r[1]), True
                used.add(i)
                read.update(x for x in lin[0] if x != y)
                mine.append((i, put, *r))
            if not found or lo > hi:
                return True  # no range in this case: stop
            hull[:] = [min(lo, hull[0]), max(hi, hull[1])] if hull else [lo, hi]
            ranged[tuple(case[w] for w in domains)] = mine
            return False

        domains = {w: tuple(dom[w]) for w in sorted(dom, key=self.table.name)}
        keys = [self._premise_key(i) for i in coupling]
        try:
            found = find_case(keys, domains, self.p, CASE_SPLIT_NODE_CAP, no_range)
        except P.ExpansionLimit:
            return False
        if not isinstance(found, AllPass):
            return False
        tags = [t for i in coupling for t in self._premise_tags(i)]
        tags += self._domain_tags(domains)
        tags += [t for i in sorted(used) for t in self._premise_tags(i)]
        tags += self._domain_tags(sorted(read, key=self.table.name))
        held = {w: self._domains[w] for w in domains}
        entry = _LazyProof(self._hull_entry, y, tuple(hull), coupling, held, ranged)
        if not self._narrow_domain(y, hull[0], hull[1], list(dict.fromkeys(tags)), entry=entry):
            return False
        self.case_hulls += 1
        return True

    def _hull_entry(
        self,
        y: Var,
        hull: tuple[int, int],
        coupling: list[int],
        held: dict[Var, _Domain],
        ranged: dict[tuple[int, ...], list[tuple[int, P.Poly, int, int, int]]],
    ) -> int:
        """Rule H's proof of y in ``hull``: Cases over the group's cases, each giving y a range in the hull.

        ``held`` holds the group's variables, by name, with their domains;
        ``coupling`` the premises that tie them; ``ranged`` each case's
        values (in that order) -> the premises that range y there, with the
        case's values put in, y's range and Reduce's j. In a case, each such
        premise's key = 0, with the case's values put in by Rewrites with
        its Assume leaves, gives y's range by the open end (_open_end_entry:
        Match, Interval, Reduce, Rewrite); Meet joins the premises' ranges,
        and Weaken widens the result to the hull.
        """
        p = self.p
        term = self._var_term(y)
        goal = Range(term, *hull)
        vs = list(held)
        ends: dict[tuple, int] = {}  # (premise, its group variables' values) -> y's range there

        def open_end(i: int, put: P.Poly, j: int, a: Mapping[Var, int], leaf: Callable[[Var, int], int]) -> int:
            key = self._premise_key(i)
            own = sorted(P.key_vars(key) & held.keys())
            at = ends.get((i, *(a[x] for x in own)))
            if at is None:
                values = tuple((x, leaf(x, a[x]), P.const(a[x], p)) for x in own)
                reading = self._read_under(self._key_proof(i), self._poly_expr(dict(key)), values, last=EqZero(P.freeze(put)))
                at = ends[(i, *(a[x] for x in own))] = self._open_end_entry(reading, put, y, j)
            return at

        def case_proof(a: Mapping[Var, int], leaf: Callable[[Var, int], int]) -> tuple[int, dict]:
            at, lo, hi = None, 0, p - 1
            for i, put, r_lo, r_hi, j in ranged[tuple(a[v] for v in vs)]:
                end = open_end(i, put, j, a, leaf)
                if at is None:
                    at, lo, hi = end, r_lo, r_hi
                else:
                    lo, hi = max(lo, r_lo), min(hi, r_hi)
                    at = self.log.derive("Meet", Range(term, lo, hi), (at, end))
            if (lo, hi) != hull:
                at = self.log.derive("Weaken", goal, (at,))
            return at, {}

        cons = [self._key_proof(i) for i in coupling]
        rows = [dict(zip(vs, row, strict=True)) for row in ranged]
        return self._cases_entry(goal, cons, held, rows, case_proof)

    def _open_end_range(self, coeffs: dict[Var, int], c0: int, y: Var) -> tuple[int, int, int] | None:
        """IB's open end on c0 + sum c_x * x + c_y * y = 0, every x ranged: y's range and its j, or None.

        As _rule_ib_open, without one-hot groups: y = k * (c0 + sum c_x * x)
        with k = -1/c_y, read with signed integers over the ranges, is some
        integer in [lo, hi]; if that crosses no multiple of p, y lies in
        [lo - j*p, hi - j*p] with j = lo // p. Its steps are those of
        _open_end_entry.
        """
        p = self.p
        k = (p - pow(coeffs[y], p - 2, p)) % p
        lo = hi = _signed(c0 * k % p, p)
        for x, c in coeffs.items():
            if x != y:
                w, d = _signed(c * k % p, p), self._domains[x]
                lo += min(w * d.lo, w * d.hi)
                hi += max(w * d.lo, w * d.hi)
        j = lo // p
        if hi // p != j or hi - lo >= p - 1:
            return None
        return lo - j * p, hi - j * p, j

    def _rule_c_group(self, x: Var) -> tuple[dict, list[int]] | None:
        """Rule C's scan: x's group (_case_group). None if it has no coupling
        premise, or more than CASE_SPLIT_GROUP_CAP cases (counted)."""
        group = self._case_group([x])
        if group is None:
            self.case_split_capped += 1
            return None
        return group if group[1] else None

    def _rule_qc(self, k: P.Key) -> Implied | None:
        """Rule QC (query-time case split): q holds in every case of its finite-set variables.

        Uses: the query q (zero key k, under the solved equations), the
        finite sets of its variables, and the premises that tie them to
        other variables with finite sets (_case_group, as rule C groups).
        Every model, restricted to the group, is a case: a solution of those
        premises over the sets. q holds in a case if, with the case's values
        put in, it is 0, or what is left is proved by rules N, S and NZ here (it
        then holds in every model, so in those of the case). The search
        (enumeration.find_case, rule C's) looks for a case where q does not
        hold, and stops at the first; with none, q holds in every model.
        A case the cheap check misses gets the fork tier (_qc_fork): a fork
        with the seeds fixed to the case's values, whose propagation may
        prove q or find no model there.
        Changes the store: nothing. It answers q. A group with no case (a
        contradiction) or over the caps: counted, nothing used.
        Its proof (pending, _qc_entry): Cases over the group's cases, each
        proved as the search proved it. A fork's proof of its case is made
        when q holds, and the verdict keeps only the entries it rests on
        (_fork_proof): no fork outlives the query.
        Example: load flags f0..f3, each in {0, 1, 2}, with premises that
        allow four cases (one flag nonzero in each): 2 f0 f2 + f1 f2 + 2 f1 f3
        + 3 f2 f3 is 0 in each, so it holds.
        """
        seeds = sorted((v for v in P.key_vars(k) if self._finite(v)), key=self.table.name)
        if not seeds:
            return None
        group = self._case_group(seeds, one_variable=True)
        if group is None:
            self.query_split_capped += 1
            return None
        dom, coupling = group
        self.query_splits += 1
        q = dict(k)
        used: list[Implied] = []  # rules N, S and NZ on what a case leaves, and the forks
        # The seeds' values -> the fork and its verdict on q there.
        forks: dict[tuple, tuple[PolySolver, Implied] | None] = {}
        # The seeds' values -> how q holds there: None (q is 0 with them put
        # in), the cheap check's verdict on what is left, or the fork and its
        # verdict (then the fork's proof, once q holds).
        how: dict[tuple, Implied | tuple[PolySolver, Implied] | _ForkProof | None] = {}
        can_fork = self._use_qc_forks and self._i_depth < COND_CAP
        near = (P.key_vars(k) | set(dom)) & self.declared  # the fork's slice starts here

        def by_fork(pins: tuple) -> bool:
            # The fork fixes only the seeds, so its verdict serves every case
            # that gives them these values.
            if pins not in forks:
                if len(forks) >= QC_FORK_CAP:
                    self.query_split_capped += 1
                    forks[pins] = None
                else:
                    forks[pins] = self._qc_fork(q, pins, near)
                    if forks[pins] is not None:
                        used.append(forks[pins][1])
            return forks[pins] is not None

        def bad(case: dict) -> bool:
            consts = {x: P.const(v, self.p) for x, v in case.items()}
            left = P.zkey(P.substitute(q, consts.get, self.p, self.max_terms), self.p)
            pins = tuple((x, case[x]) for x in seeds)
            if left == P.ZERO:
                how[pins] = None
                return False
            if P.is_constant(left):
                return True  # q is a nonzero constant in this case
            v = self._cheap_check(left)
            if isinstance(v, Implied):
                used.append(v)
                how[pins] = v
                return False
            if can_fork and by_fork(pins):
                how[pins] = forks[pins]
                return False
            return True

        # Ties in the search order go by name: Var ids depend on interning order.
        domains = {w: tuple(dom[w]) for w in sorted(dom, key=self.table.name)}
        keys = [self._premise_key(i) for i in coupling]
        try:
            found = find_case(keys, domains, self.p, CASE_SPLIT_NODE_CAP, bad)
        except P.ExpansionLimit:
            return None
        self.query_split_nodes += found.nodes
        if isinstance(found, NoSolution):
            self.query_split_unsat += 1  # no model: counted, nothing used
            return None
        if isinstance(found, GaveUp):
            self.query_split_capped += 1
            return None
        if isinstance(found, Found):
            return None
        self.query_split_proved += 1
        for pins, answer in how.items():
            if isinstance(answer, tuple):
                how[pins] = self._fork_proof(*answer)
        tags = [t for i in coupling for t in self._premise_tags(i)]
        held = {w: self._domains[w] for w in domains}
        cons = [(self._premise_now(i), self._premise_key(i), self._premises[i].lead) for i in coupling]
        proof = _LazyProof(self._qc_entry, k, seeds, held, cons, how)
        return replace(self._merged("qc-split", used, tags + self._domain_tags(domains)), proof=proof)

    def _qc_entry(
        self,
        k: P.Key,
        seeds: list[Var],
        held: dict[Var, _Domain],
        cons: list[tuple[tuple[int, Expr, tuple], P.Key, int]],
        how: dict[tuple, Implied | _ForkProof | None],
    ) -> int:
        """Rule QC's proof of k = 0: Cases over every case of the group, each proved as the search proved it.

        ``held`` holds the group's variables, by name, with the domains
        the search read; ``cons`` each coupling premise's reading then
        (_premise_now), key and the reading's leading coefficient (the
        reading is lead * key); ``how`` how k = 0 holds for each value of
        the seeds (the goal's variables with a set). The cases are found
        again (all_cases): the search found each and passed it. In a case,
        with the seeds' Assume leaves x - v = 0: k with v put in for each x
        is 0 (Zero), or the cheap check proved its key (Match of that proof),
        and Rewrites by the leaves write each x back; or a fork with the
        seeds fixed proved k = 0 (the entries its proof rests on, which the
        verdict kept, adopted), resting on its own Assume leaves, which the
        Cases discharges for that case.
        """
        p = self.p
        goal = EqZero(k)
        domains = {v: tuple(sorted(d.values)) for v, d in held.items()}
        found = all_cases([key for _, key, _ in cons], domains, p, CASE_SPLIT_NODE_CAP)
        if not isinstance(found, Solutions):  # by the search that proved k, never
            return self.log.hole(goal, "_rule_qc", ())
        made: dict[tuple, tuple[int, dict]] = {}

        def case_proof(a: Mapping[Var, int], leaf: Callable[[Var, int], int]) -> tuple[int, dict]:
            pins = tuple((x, a[x]) for x in seeds)
            if pins not in made:
                answer = how[pins]
                if isinstance(answer, _ForkProof):
                    self.log.adopt(answer.log, answer.root)
                    for j in answer.assumed:
                        self.log.adopt(answer.log, j)
                    made[pins] = answer.root, dict(zip(seeds, answer.assumed, strict=True))
                else:
                    values = tuple((x, leaf(x, c), P.const(c, p)) for x, c in pins)
                    made[pins] = self._key_read_back(answer, dict(k), values, "_rule_qc"), {}
            return made[pins]

        readings = [self._key_entry(*c) for c in cons]
        return self._cases_entry(goal, readings, held, found.cases, case_proof)

    def _key_entry(self, reading: tuple[int, Expr, tuple], key: P.Key, lead: int) -> int:
        """The log entry for key = 0 from a premise's reading taken earlier (_premise_now's), lead * key: as _key_proof."""
        at, written, values = reading
        if values:
            at = self._read_under(at, written, values, last=EqZero(tuple((m, c * lead % self.p) for m, c in key)))
        if lead == 1 and self.log[at].rule != "Input":
            return at  # the reading is the key itself
        return self.log.derive("Match", EqZero(key), (at,), c=pow(lead, self.p - 2, self.p))

    def _key_read_back(self, verdict: Implied | None, q: P.Poly, values: tuple, site: str) -> int:
        """The log entry for q = 0 from ``verdict``, a proof of q's key with ``values`` put in.

        ``values`` holds (x, the log entry for x - t = 0, t) for variables of
        q, whose t mention none of them. q with them put in is 0 (Zero;
        ``verdict`` is then not read), or lead * its key (Match of the
        verdict's proof; a Hole named after ``site`` if it has none); then
        Rewrites by each equation write its x back (_read_back).
        """
        p = self.p
        a = P.substitute(q, {x: t for x, _, t in values}.get, p, self.max_terms)
        if not a:
            at = self._zero_proof()
        else:
            left = P.zkey(a, p)
            at = self._match_key(self._proof_or_hole(verdict, EqZero(left), site), left, a[left[0][0]])
        return self._read_back(at, q, values, EqZero)

    @staticmethod
    def _fork_proof(fork: PolySolver, verdict: Implied) -> _ForkProof:
        """What rule QC's proof needs of a fork that proved a case: the fork's proof, made now, and the entries it rests on.

        ``verdict`` is the fork's on the case, its proof pending in the
        fork's log. Nothing else of the fork is kept, so the fork can go.
        """
        root = fork._proof(verdict)
        return _ForkProof(fork.log.kept((root, *fork._assumed)), root, fork._assumed)

    def _qc_fork(
        self, q: P.Poly, pins: tuple[tuple[Var, int], ...], near: set[Var]
    ) -> tuple[PolySolver, Implied] | None:
        """Rule QC's fork tier: q holds where every x of ``pins`` is its value v.

        A fork (_assuming) with the premises x - v, sliced from ``near``:
        the case holds if the fork has no model (_nonzero_contradicted) or
        rules N, S and NZ prove q there, under the fork's solved equations.
        Its propagation (D, O, S', IB, NZ', GR) does the work the cheap
        check alone cannot. The fork is asked only cheap checks, so it
        makes no fork itself. The fork and its verdict, whose proof (pending,
        in the fork's log) is of q = 0: ExFalso from the contradiction, or
        the cheap check's proof read back through the fork's solved
        equations (_key_read_back). None if neither, or the fork is over its
        cap.
        """
        polys = [P.add(P.var_poly(x), P.const(v, self.p), self.p, -1) for x, v in pins]
        tag = "assume case " + ", ".join(f"{self.table.name(x)} = {v}" for x, v in pins)
        fork = self._assuming(polys[0], near, tag, also=polys[1:])
        if fork is None:
            return None
        self.query_split_forks += 1
        verdict = fork._nonzero_contradicted()
        if verdict is not None:
            proof = _LazyProof(fork._ex_falso, verdict.proof, EqZero(P.freeze(q)))
        else:
            try:
                left = P.zkey(fork._apply_solved(q), self.p)
            except P.ExpansionLimit:
                return None
            v = fork._cheap_check(left)
            if not isinstance(v, Implied):
                return None
            values = fork._solved_values(P.variables_of(q))
            proof = _LazyProof(fork._key_read_back, v, q, values, "_qc_fork")
            verdict = fork._with_solved_tags(v, P.variables_of(q))
        self.query_split_fork_proved += 1
        return fork, replace(verdict, proof=proof)

    def _case_group(
        self, seeds: Iterable[Var], one_variable: bool = False
    ) -> tuple[dict, list[int]] | None:
        """(each variable's set of values, coupling premise ids) for ``seeds``.

        Every seed has a finite set. A coupling premise mentions, under the
        solved equations, two or more variables, each with a finite set of
        values (of any size); the group is what such premises reach from the
        seeds. With ``one_variable``, a premise over one variable of the
        group is taken too: rule D reads it into the set only if its factors
        are linear (y^2 - 20 = 0 is not), so the search must check it. Rules
        C and QC are sound for any subset of the premises; the whole group
        matters for completeness only. None if the group has more than
        CASE_SPLIT_GROUP_CAP cases.
        """
        dom: dict[Var, list[int]] = {}
        cases = 1
        todo: list[Var] = []
        for x in seeds:
            if x not in dom:
                dom[x] = sorted(self._domains[x].values)
                cases *= len(dom[x])
                todo.append(x)
        if cases > CASE_SPLIT_GROUP_CAP:
            return None
        coupling: list[int] = []
        seen: set[int] = set()  # taken or not, each premise is looked at once
        while todo:
            for i in self._coi_premise_ids(todo.pop()):
                if i in seen:
                    continue
                seen.add(i)
                # The syntax first, so a flag that gates many data premises
                # does not expand them all.
                if not all(self._finite(v) for v in self._vars_now(i)):
                    continue
                vs = self._vars_from_key(i)
                if len(vs) == 1 and one_variable and next(iter(vs)) in dom:
                    coupling.append(i)  # over a variable of the group: it adds none
                    continue
                if len(vs) < 2 or not all(self._finite(v) for v in vs):
                    continue  # a domain premise, or one that cancelled down
                coupling.append(i)
                for w in vs - dom.keys():
                    dom[w] = sorted(self._domains[w].values)
                    cases *= len(dom[w])
                    todo.append(w)
                if cases > CASE_SPLIT_GROUP_CAP:
                    return None
        return dom, coupling

    # ------------------------------------------------------------ work list

    def _enqueue(self, ids: Iterable[int]) -> None:
        """Queue premises for the work list; outside a run, keep them for the next one."""
        if self._queue is None:
            self._pending.update(ids)
            return
        for i in ids:
            if i not in self._queued:
                self._queued.add(i)
                self._queue.append(i)

    def _requeue_premises_of(self, vs: Iterable[Var]) -> None:
        """Queue every premise that mentions one of ``vs`` (see _enqueue)."""
        for v in vs:
            self._enqueue(self._coi_premise_ids(v))

    def _ready(self, j: int) -> None:
        """Queue equation j for a check."""
        if j not in self._eq_queued:
            self._eq_queued.add(j)
            heapq.heappush(self._eq_ready, j)

    def _wait(self, j: int) -> None:
        """Equation j was rejected: wait on its variables and the premises that mention them."""
        e = self._eqs[j]
        vs = frozenset(self._vars_under_solved(e.written))
        ids = frozenset(i for v in vs for i in self._coi_premise_ids(v))
        e.wait_vars, e.wait_premises = vs, ids
        self._waiting.add(j)
        for v in vs:
            self._waiting_on_var[v].add(j)
        for i in ids:
            self._waiting_on_premise[i].add(j)

    def _wake(self, ids: Iterable[int], vs: Iterable[Var]) -> None:
        """Queue the waiting equations that read a premise in ``ids`` or a variable in ``vs``."""
        if not self._waiting:
            return
        woken = set()
        for i in ids:
            woken.update(self._waiting_on_premise.get(i, ()))
        for v in vs:
            woken.update(self._waiting_on_var.get(v, ()))
        for j in woken:
            e = self._eqs[j]
            self._waiting.discard(j)
            for v in e.wait_vars:
                self._waiting_on_var[v].discard(j)
            for i in e.wait_premises:
                self._waiting_on_premise[i].discard(j)
            self._ready(j)

    # ------------------------------------------------------------ helpers

    def _var(self, name: str) -> Var:
        """The Var of a name; a fresh variable's name is a caller error."""
        try:
            return self.table.var(name)
        except KeyError as exc:
            raise UndefinedVariable(str(exc)) from None

    def _plain(self, name: str) -> P.Poly:
        """Lookup for expanding: a name is its variable, or its solved value."""
        v = self._var(name)
        if v in self._solved:
            return self._solved[v]
        return P.var_poly(v)

    def _as_written(self, name: str) -> P.Poly:
        """Lookup that ignores the solved equations: a name is its variable."""
        return P.var_poly(self._var(name))

    def _apply_solved(self, a: P.Poly) -> P.Poly:
        """``a`` with every solved variable replaced by its value."""
        if not self._solved:
            return a
        return P.substitute(a, self._solved.get, self.p, self.max_terms)

    def _solved_tags(self, vs) -> tuple[str, ...]:
        return tuple(
            sorted({t for v in vs if v in self._solved for t in self._solved_tag[v]})
        )

    def _solved_tags_of(self, e: Expr) -> tuple[str, ...]:
        """Tags of the solved equations that rewrite the expression ``e``."""
        if not self._solved:
            return ()
        return self._solved_tags(self._var(n) for n in variables(e))

    def _declared_vars(self, e: Expr, what: str) -> list[Var]:
        """The Vars of ``e``; all must be declared (premises and ranges only)."""
        out = []
        for n in variables(e):
            v = self._var(n)
            if v not in self.declared:
                raise UndefinedVariable(f"{what} mentions undeclared {n}")
            out.append(v)
        return out
