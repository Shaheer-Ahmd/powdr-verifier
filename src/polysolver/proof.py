"""Derivations: each fact the solver holds or proves, and the step that gave it.

The log holds one entry per step. An entry names its rule, the entries it
read (its premises), the data its side condition needs, and the fact it
concludes. Entries never change. When a record of the store narrows, or is
read again under new solved equations, a new entry is added and the record
points at it, so a fact a rule read stays in the log after the record has
moved on. A certificate is the part of the log that an answer's entry
reaches.

Rules carry the names of the rule calculus: RULES are its rules, and each
entry is one application of one of them. A Rewrite reads one equation
x - t = 0, first, and the fact it rewrites; several equations make a chain
of Rewrites, one for each. A leaf is an entry that no rule concludes:
- Input: one of the caller's facts, with the caller's tag;
- Name: r - e = 0 for an internal name r of e; every model extends by r := e;
- Def: a query's definition of a variable;
- Assume: the assumption of a case being argued (Split or Cases);
- Hole: a step whose rule does not record itself yet. It keeps where it was
  made and the tags it rests on, so a certificate that reaches a Hole is
  incomplete, and says where.

The ids of a log and of its children come from one counter, so a premise
always has a smaller id than the entries that read it. A child log (a fork)
reads its parent's entries; the parent never sees the child's. Which models
an entry holds in follows from its leaves, not from the log it is in: one
that rests on no Def or Assume leaf holds in every model of the caller's
facts, and one that does holds only where those definitions or assumptions
do.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterable, Iterator
from dataclasses import dataclass, field

from .table import Var

FrozenPoly = tuple  # a polynomial as poly.freeze gives it: ((monomial, coeff), ...)


@dataclass(frozen=True, slots=True)
class Written:
    """An expression over names (expr.Expr), not expanded.

    A caller's fact is kept as written: the solver expands a premise only
    when a query first needs it, and some never are. It is not copied: the
    solver keeps the same object for the premise, and relies on it not
    changing either way. A step of a chain of Rewrites between a written
    fact and its expansion holds the written expression with some of its
    variables replaced by expressions of their values.
    """

    expr: object

    @staticmethod
    def of(e: object) -> Written:
        return Written(e)


Term = FrozenPoly | Written  # a polynomial, expanded and frozen, or as written


# ------------------------------------------------------------ facts


@dataclass(frozen=True, slots=True)
class EqZero:
    """e = 0."""

    e: Term


@dataclass(frozen=True, slots=True)
class NonZero:
    """e != 0."""

    e: Term


@dataclass(frozen=True, slots=True)
class Range:
    """lo <= [[e]] <= hi: a range. [[e]] is e's value as an integer in [0, p)."""

    e: Term
    lo: int
    hi: int


@dataclass(frozen=True, slots=True)
class InSet:
    """[[e]] in ``values``: a finite set."""

    e: Term
    values: frozenset[int]


@dataclass(frozen=True, slots=True)
class IntRange:
    """L <= N(e) <= H: an integer range, for an affine e.

    N(e) is e's integer value: w_0 + sum w_i * [[x_i]], each w_i the signed
    value (in (-p/2, p/2)) of e's coefficient as written. N(e) = 0 is
    IntRange(e, 0, 0).
    """

    e: FrozenPoly
    L: int
    H: int


@dataclass(frozen=True, slots=True)
class InDomain:
    """lo <= [[e]] <= hi, and [[e]] in ``values`` if given: what a domain holds.

    [[e]] is e's value as an integer in [0, p). With ``values``, lo and hi
    are their least and greatest.
    """

    e: Term
    lo: int
    hi: int
    values: frozenset[int] | None = None


@dataclass(frozen=True, slots=True)
class OneHot:
    """onehot(x_1, ..., x_n): one x_i is 1, and the others are 0."""

    xs: tuple[Var, ...]


@dataclass(frozen=True, slots=True)
class Gated:
    """g != 0 => lo <= [[e]] <= hi: a gated range."""

    g: Term
    e: Term
    lo: int
    hi: int


@dataclass(frozen=True, slots=True)
class AnyOf:
    """AnyOf(G_1, ..., G_k): every fact of some option G_i holds."""

    options: tuple[tuple[Fact, ...], ...]


@dataclass(frozen=True, slots=True)
class Bottom:
    """No model: every fact follows."""


@dataclass(frozen=True, slots=True)
class CaseDef:
    """f := (c = 0 ? a : b): f is a where c = 0, and b elsewhere."""

    f: Var
    c: FrozenPoly
    a: FrozenPoly
    b: FrozenPoly


Fact = (
    EqZero | NonZero | Range | InSet | IntRange | InDomain
    | OneHot | Gated | AnyOf | Bottom | CaseDef
)


@dataclass(frozen=True, slots=True)
class Variable:
    """A variable in an entry's data, so a certificate can number it as it numbers its polynomials."""

    v: Var


# ------------------------------------------------------------ rules

RULES = frozenset(
    {
        # equality
        "Zero",
        "Match",
        "SumSplit",
        "Rewrite",
        # ranges and finite sets
        "FullRange",
        "Weaken",
        "Hull",
        "Enumerate",
        "Meet",
        "MeetSet",
        "Filter",
        "Pin",
        "Invert",
        "ExcludeRoot",
        "ExcludeLow",
        "ExcludeHigh",
        "OpenGate",
        # definitions
        "CaseZero",
        "CaseNonzero",
        "Define",
        # disjunction and contradiction
        "AnyOf",
        "ExFalso",
        "EmptySet",
        "EmptyRange",
        "Conflict",
        # no zero divisors
        "NonzeroConst",
        "NonzeroMul",
        "Cancel",
        "Roots",
        "UnitCancel",
        # integer values
        "Interval",
        "IntervalGroup",
        "ExactZero",
        "Reduce",
        "NonzeroInterval",
        "IntBound",
        "IntBoundGroup",
        "NoWrap",
        "OneHotSum",
        # case cover
        "Split",
        "Cases",
        "OneHotSelect",
        "OneHotLast",
    }
)
LEAVES = frozenset({"Input", "Name", "Def", "Assume", "Hole"})
# Leaves that limit where an entry holds: a query's definitions, a case's assumption.
SCOPED = frozenset({"Def", "Assume"})
_NONE: frozenset[int] = frozenset()
_NO_DATA: dict = {}  # the data of every entry that has none: shared, never changed


@dataclass(frozen=True, slots=True)
class Entry:
    """One step: ``rule`` concludes ``fact`` from the entries ``premises``.

    ``data`` is the witness that makes checking the step a computation (the
    variable a Rewrite replaces, a factorization, a scaling factor, the
    cases), and for a leaf what names it. It is never changed after the
    entry is made.
    """

    rule: str
    fact: Fact
    # In the order the rule lists them. Rewrite: the equation x - t = 0
    # first (x not in t, and x's coefficient 1), then the fact phi it
    # rewrites; its data "x" (a Variable) is x. The conclusion phi' is a
    # fact of phi's kind that agrees with phi once x is replaced by t in
    # both: phi' may be phi with x replaced by t, or phi with t written
    # back as x.
    premises: tuple[int, ...] = ()
    data: dict = field(default_factory=dict)


class Log:
    """The entries of one solver, append-only; a child log is a fork's."""

    def __init__(self, parent: Log | None = None) -> None:
        self.parent = parent
        self._ids: Iterator[int] = parent._ids if parent is not None else itertools.count()
        self._entries: dict[int, Entry] = {}
        # Each entry's Def and Assume leaves, set when it is added. Only these
        # are kept per entry: they are few, while all of an entry's leaves
        # grow along a chain of narrowings, and keeping them for every entry
        # would cost the square of the chain's length.
        self._scope: dict[int, frozenset[int]] = {}

    def child(self) -> Log:
        """A log for a fork: it reads this log's entries, and this log never sees its own."""
        return Log(self)

    def derive(self, rule: str, fact: Fact, premises: Iterable[int] = (), **data) -> int:
        """Add the step ``rule`` from ``premises`` to ``fact``; its id."""
        if rule not in RULES:
            raise ValueError(f"not a rule: {rule!r}")
        premises = tuple(premises)
        if rule == "Rewrite" and len(premises) != 2:
            raise ValueError(f"Rewrite reads one equation and one fact, not {len(premises)} premises")
        for i in premises:
            self[i]  # a premise must be an entry this log can read
        return self._add(Entry(rule, fact, premises, data or _NO_DATA))

    def leaf(self, kind: str, fact: Fact, **data) -> int:
        """Add a leaf of ``kind`` (one of LEAVES) for ``fact``; its id."""
        if kind not in LEAVES:
            raise ValueError(f"not a leaf: {kind!r}")
        return self._add(Entry(kind, fact, (), data))

    def hole(self, fact: Fact, site: str, tags: Iterable[str]) -> int:
        """A leaf for a step whose rule does not record itself yet."""
        return self.leaf("Hole", fact, site=site, tags=tuple(tags))

    def _add(self, entry: Entry) -> int:
        i = next(self._ids)
        if entry.rule in SCOPED:
            scope = frozenset((i,))
        else:
            scopes = [self._owner(k)._scope[k] for k in entry.premises]
            scope = _NONE
            for s in scopes:  # the union, sharing a premise's set when it is all of it
                scope = s if scope <= s else scope if s <= scope else scope | s
        self._entries[i] = entry
        self._scope[i] = scope
        return i

    def _owner(self, i: int) -> Log:
        log: Log | None = self
        while log is not None:
            if i in log._entries:
                return log
            log = log.parent
        raise KeyError(f"no entry {i} in this log")

    def __getitem__(self, i: int) -> Entry:
        return self._owner(i)._entries[i]

    def __contains__(self, i: int) -> bool:
        try:
            self._owner(i)
        except KeyError:
            return False
        return True

    def __len__(self) -> int:
        """The number of entries this log holds itself, not its parent's."""
        return len(self._entries)

    def leaves(self, i: int) -> frozenset[int]:
        """The leaves entry ``i`` rests on (itself, if it is a leaf), found by walking its derivation."""
        return self.rests_on(i, LEAVES)

    def rests_on(self, i: int, kinds: Iterable[str]) -> frozenset[int]:
        """The leaves of entry ``i`` whose kind is one of ``kinds``."""
        kinds = frozenset(kinds)
        return frozenset(j for j in self.reach(i) if self[j].rule in kinds)

    def scope(self, i: int) -> frozenset[int]:
        """The Def and Assume leaves of entry ``i``: empty if it holds in every model of the caller's facts."""
        return self._owner(i)._scope[i]

    def holes(self, i: int) -> frozenset[int]:
        """The Hole leaves of entry ``i``: empty if its derivation is complete."""
        return self.rests_on(i, ("Hole",))

    def reach(self, root: int) -> list[int]:
        """The ids of the entries ``root`` rests on, and root, premises first."""
        seen = {root}
        todo = [root]
        while todo:
            for k in self[todo.pop()].premises:
                if k not in seen:
                    seen.add(k)
                    todo.append(k)
        return sorted(seen)
