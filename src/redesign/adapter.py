"""Builds the PolySolver for one direction. The only place the sweep makes one."""

from __future__ import annotations

from src.polysolver import Expr, Implied, PolySolver, VarTable, variables
from src.polysolver.bounds import BoundPolySolver

from .circuit import Circuit, byte_ranges
from .tables import BITWISE_LOOKUP, MAX_BITS, VARIABLE_RANGE_CHECKER

HINT_TAG = "hint:"  # tag prefix of powdr's substitutions, in verdicts and solved_log


def reference_solver(
    table: VarTable,
    ref: Circuit,
    use_ranges: bool = True,
    hints: list[tuple[str, Expr]] = (),
    constants: bool = False,
    one_hot: bool = True,
    case_split: bool = True,
    active_selector: str | None = None,
) -> PolySolver:
    """Premises and ranges from the reference side only (the polarity rule).

    The solver first propagates: it derives domains from the premises and
    pins what they decide, with ``constants`` from a premise x - c, with
    ``one_hot`` from booleanity, flag groups and selectors.
    Active reference lookups on known range/byte tables also contribute
    ranges. Interval propagation uses only those ranges and the reference
    equations, with no-wrap checks; all table interpretation stays here.
    ``hints`` are candidate solved equations x = t over reference columns,
    given to the solver in one call and tried in order. The solver keeps
    only those that follow from what it knows (a hint equal to a pin is kept
    too), runs D and O after each one it keeps, and tries a rejected hint
    again when something it reads changes. A hint rejected in the end costs
    completeness only. With ``case_split``, a hint about a variable with
    three values that the check cannot decide gets a case split over the
    variable's group (rule C).
    """
    # All proxy names are private to this solver. They represent reference
    # expressions, never candidate witnesses or additional assumptions.
    # Reserve them before constructing the solver so premises stay declared.
    proxies = {}
    names = set(ref.columns)
    if use_ranges:
        for i, bi in enumerate(ref.stateless):
            positions = (
                (0,)
                if bi["id"] == VARIABLE_RANGE_CHECKER
                else (0, 1, 2)
                if bi["id"] == BITWISE_LOOKUP
                else ()
            )
            for j in positions:
                name = f"__lookup_range_{i}_{j}"
                while name in names:
                    name += "_"
                names.add(name)
                proxies[i, j] = name
    s = BoundPolySolver(
        table,
        declared=names,
        constants=constants,
        one_hot=one_hot,
        case_split=case_split,
    )
    for i, c in enumerate(ref.constraints):
        s.add_premise(c, tag=f"{ref.label}:c{i}")
    if use_ranges:
        for x, lo, hi in byte_ranges(ref):
            s.add_range(x, lo, hi, tag=f"{ref.label}:bytes:{x}")
    if active_selector is not None:
        # The caller has checked the inactive branch separately.
        s.add_range(active_selector, 1, 1, tag="active-selector")
    s.propagate()
    activated = set()
    if use_ranges:
        _close_lookup_ranges(s, ref, proxies, activated)
    if hints:
        s.add_solved_all([(x, t, f"{HINT_TAG}{x}") for x, t in hints])
        # Hints can prove a gated lookup active, or make its width/opcode
        # constant. Add only facts now entailed by the reference side.
        while use_ranges and _close_lookup_ranges(s, ref, proxies, activated):
            _retry_rejected(s, hints)
    return s


def _constant(s: PolySolver, e: Expr) -> int | None:
    key = s.normal_form(e)
    if key == ():
        return 0
    if key is not None and len(key) == 1 and key[0][0] == ():
        return key[0][1]
    return None


def _close_lookup_ranges(s, ref, proxies, activated) -> int:
    """Reference-only table facts; a proved nonzero multiplicity is required.

    Byte/range table semantics agree with tables.is_row. A fresh proxy q
    abbreviates an arbitrary argument L, with premise L-q=0 and q's range.
    Every reference assignment extends uniquely to q=L, so these facts add
    no restriction beyond the lookup itself. No PC table is consulted.
    """
    total = 0
    while True:
        added = 0
        for i, bi in enumerate(ref.stateless):
            if bi["id"] not in (VARIABLE_RANGE_CHECKER, BITWISE_LOOKUP):
                continue
            mult = _constant(s, bi["mult"])
            if mult is None or mult == 0:
                continue
            forms = []
            args = bi["args"]
            if bi["id"] == VARIABLE_RANGE_CHECKER and len(args) == 2:
                bits = _constant(s, args[1])
                if bits is not None and bits <= MAX_BITS:
                    forms = [(0, 2**bits - 1)]
            elif bi["id"] == BITWISE_LOOKUP and len(args) == 4:
                op = _constant(s, args[3])
                if op in (0, 1):
                    forms = [(0, 255), (1, 255), (2, 0 if op == 0 else 255)]
            for j, top in forms:
                if (i, j) in activated:
                    continue
                activated.add((i, j))
                value = s.normal_form(args[j])
                if value is None or not value or all(m == () for m, _ in value):
                    continue
                tag = f"{ref.label}:lookup-range:b{i}:a{j}"
                # Record the solved equations used to establish activity,
                # width/opcode, and the argument's rewritten form.
                read = set().union(*(variables(e) for e in [bi["mult"], *args]))
                under = s._solved_tags(s.table.var(n) for n in sorted(read))
                if under:
                    tag += " under " + ", ".join(under)
                if (
                    len(value) == 1
                    and len(value[0][0]) == 1
                    and value[0][0][0][1] == 1
                    and value[0][1] == 1
                ):
                    name = s.table.name(value[0][0][0][0])
                else:
                    name = proxies[i, j]
                    s.add_premise([args[j], "-", name], tag=tag)
                s.add_range(name, 0, top, tag=tag)
                added += 1
        total += added
        if not added:
            return total
        s.propagate()


def _retry_rejected(s: PolySolver, hints) -> None:
    """Retry only rejected hints, retaining one final log entry per equation."""
    by_tag = {
        tag: i
        for i, (tag, verdict, _) in enumerate(s.solved_log)
        if not isinstance(verdict, Implied)
    }
    pending = [(x, t, f"{HINT_TAG}{x}") for x, t in hints if f"{HINT_TAG}{x}" in by_tag]
    if not pending:
        return
    before = len(s.solved_log)
    accepted = s.solved_accepted
    retried = s.solved_on_retry
    s.solved_rejected -= len(pending)
    s.add_solved_all(pending)
    # add_solved_all also counts retries within this batch. These equations
    # were all rejected in an earlier batch, so count each new acceptance once.
    s.solved_on_retry = retried + s.solved_accepted - accepted
    latest = s.solved_log[before:]
    del s.solved_log[before:]
    for entry in latest:
        s.solved_log[by_tag[entry[0]]] = entry
