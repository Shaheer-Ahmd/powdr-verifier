"""Builds the PolySolver for one direction. The only place the sweep makes one."""

from __future__ import annotations

from src.polysolver import Expr, Implied, PolySolver, VarTable, variables
from src.polysolver.bounds import BoundPolySolver

from .circuit import Circuit, byte_ranges
from .table_context import RESERVED_BUSES, valid_tuple_sizes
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
    by_expression = {}
    names = set(ref.columns)
    if use_ranges:
        for i, bi in enumerate(ref.stateless):
            positions = (
                (0,)
                if bi["id"] == VARIABLE_RANGE_CHECKER
                else (0, 1, 2)
                if bi["id"] == BITWISE_LOOKUP
                else (0, 1)
                if _tuple_sizes(ref, bi["id"]) is not None and len(bi["args"]) == 2
                else ()
            )
            for j in positions:
                if j >= len(bi["args"]) or not variables(bi["args"][j]):
                    continue
                expression = repr(bi["args"][j])
                if expression in by_expression:
                    proxies[i, j] = by_expression[expression]
                    continue
                name = f"__lookup_range_{i}_{j}"
                while name in names:
                    name += "_"
                names.add(name)
                proxies[i, j] = name
                by_expression[expression] = name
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
    conditional = set()
    if use_ranges:
        _conditional_lookup_ranges(s, ref, conditional)
    activated = set()
    if use_ranges:
        _close_lookup_ranges(s, ref, proxies, activated)
    if hints:
        _powdr_hints(s, [(x, t, f"{HINT_TAG}{x}") for x, t in hints])
        # Hints can prove a gated lookup active, or make its width/opcode
        # constant. Add only facts now entailed by the reference side.
        while use_ranges and _close_lookup_ranges(s, ref, proxies, activated):
            _retry_rejected(s, hints)
        if use_ranges:
            _conditional_lookup_ranges(s, ref, conditional)
    return s


def _conditional_lookup_ranges(s, ref, registered):
    """Interpret reference lookup ranges as gated polynomial-layer inputs.

    A disabled lookup grants no unconditional range. The polynomial solver
    may use a template only in cases where its own reference facts prove
    the gate nonzero; all table interpretation remains in this adapter.
    """
    for i, bi in enumerate(ref.stateless):
        args = bi["args"]
        forms = []
        if bi["id"] == VARIABLE_RANGE_CHECKER and len(args) == 2:
            bits = _constant(s, args[1])
            if bits is not None and 0 <= bits <= MAX_BITS:
                forms = [(0, 2**bits - 1)]
        elif bi["id"] == BITWISE_LOOKUP and len(args) == 4:
            forms = [(0, 255), (1, 255), (2, 0 if _constant(s, args[3]) == 0 else 255)]
        elif len(args) == 2 and (sizes := _tuple_sizes(ref, bi["id"])) is not None:
            forms = [(slot, size - 1) for slot, size in enumerate(sizes)]
        for slot, upper in forms:
            key = (i, slot, upper)
            if key in registered:
                continue
            registered.add(key)
            s.add_conditional_range(
                args[slot],
                bi["mult"],
                0,
                upper,
                _lookup_tag(s, ref, bi, i, f"conditional:a{slot}"),
            )


def _constant(s: PolySolver, e: Expr) -> int | None:
    key = s.normal_form(e)
    if key == ():
        return 0
    if key is not None and len(key) == 1 and key[0][0] == ():
        return key[0][1]
    return None


def _tuple_sizes(reference, bus):
    """Only explicit, validated reference environments justify tuple facts."""
    if reference.tuple_table_errors or bus in RESERVED_BUSES:
        return None
    return valid_tuple_sizes(reference.tuple_tables.get(bus))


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
        equations = []
        for i, bi in enumerate(ref.stateless):
            tuple_sizes = _tuple_sizes(ref, bi["id"])
            if (
                bi["id"] not in (VARIABLE_RANGE_CHECKER, BITWISE_LOOKUP)
                and tuple_sizes is None
            ):
                continue
            activity_tags = ()
            mult = _constant(s, bi["mult"])
            if mult is None:
                # Multiplicity 1 is the common gated lookup form. A direct
                # algebraic proof can establish activity even before a
                # powdr hint supplies the corresponding solved equation.
                active = s.implies_equal(bi["mult"], 1)
                if isinstance(active, Implied):
                    mult = 1
                    activity_tags = (
                        *active.premises,
                        *(f"range {r}" for r in active.ranges),
                        *(f"solved {t}" for t in active.solved),
                    )
                    if isinstance(bi["mult"], str):
                        equations.append(
                            (bi["mult"], 1, f"{ref.label}:active-lookup:b{i}")
                        )
            if mult is None or mult == 0:
                continue
            if tuple_sizes is not None:
                activity = s.implies_equal(bi["mult"], mult)
                if not isinstance(activity, Implied):
                    continue
                activity_tags = tuple(
                    sorted(
                        {
                            *activity_tags,
                            *activity.premises,
                            *(f"range {r}" for r in activity.ranges),
                            *(f"solved {t}" for t in activity.solved),
                        }
                    )
                )
            forms = []
            args = bi["args"]
            if bi["id"] == VARIABLE_RANGE_CHECKER and len(args) == 2:
                bits = _constant(s, args[1])
                if bits is not None and bits <= MAX_BITS:
                    forms = [(0, 2**bits - 1)]
                    if bits == 1 and (i, "boolean") not in activated:
                        activated.add((i, "boolean"))
                        tag = _lookup_tag(s, ref, bi, i, "boolean", activity_tags)
                        s.add_premise([args[0], "*", [args[0], "-", 1]], tag=tag)
                        added += 1
            elif bi["id"] == BITWISE_LOOKUP and len(args) == 4:
                op = _constant(s, args[3])
                if op in (0, 1):
                    forms = [(0, 255), (1, 255), (2, 0 if op == 0 else 255)]
                if op == 1 and (i, "xor") not in activated:
                    for j in (0, 1):
                        value = _constant(s, args[j])
                        if value not in (0, 255):
                            continue
                        activated.add((i, "xor"))
                        other, result = args[1 - j], args[2]
                        rhs = other if value == 0 else [255, "-", other]
                        tag = _lookup_tag(s, ref, bi, i, "xor", activity_tags)
                        # Active XOR-table rows have byte inputs, so these
                        # are integer/field identities: y xor 0=y and
                        # y xor 255=255-y. Table interpretation stays here.
                        s.add_premise([result, "-", rhs], tag=tag)
                        added += 1
                        if isinstance(result, str):
                            equations.append((result, rhs, tag))
                        elif isinstance(other, str):
                            inverse = result if value == 0 else [255, "-", result]
                            equations.append((other, inverse, tag))
                        break
                if op == 1 and (i, "boolean-xor") not in activated:
                    bounds = [s.interval(e) for e in args[:2]]
                    if all(
                        bound is not None and 0 <= bound.lo <= bound.hi <= 1
                        for bound in bounds
                    ):
                        activated.add((i, "boolean-xor"))
                        x, y, result, _ = args
                        rhs = [[x, "+", y], "-", [[2, "*", x], "*", y]]
                        support = [
                            *activity_tags,
                            *(tag for bound in bounds for tag in bound.support),
                        ]
                        tag = _lookup_tag(s, ref, bi, i, "boolean-xor", support)
                        # On bits, XOR is the field polynomial x+y-2xy.
                        # Both bit bounds and this lookup's activity have
                        # been proved from the reference side.
                        s.add_premise([result, "-", rhs], tag=tag)
                        added += 1
                        if isinstance(result, str):
                            equations.append((result, rhs, tag))
            elif tuple_sizes is not None and len(args) == 2:
                forms = [(slot, size - 1) for slot, size in enumerate(tuple_sizes)]
            for j, top in forms:
                if (i, j) in activated:
                    continue
                value = s.normal_form(args[j])
                if value is None:
                    continue
                activated.add((i, j))
                if not value or all(m == () for m, _ in value):
                    continue
                tag = _lookup_tag(s, ref, bi, i, f"a{j}", activity_tags)
                if (
                    len(value) == 1
                    and len(value[0][0]) == 1
                    and value[0][0][0][1] == 1
                    and value[0][1] == 1
                ):
                    name = s.table.name(value[0][0][0][0])
                    if tuple_sizes is not None:
                        equality = s.implies_equal(args[j], name)
                        if not isinstance(equality, Implied):
                            continue
                        tag = _lookup_tag(
                            s,
                            ref,
                            bi,
                            i,
                            f"a{j}",
                            (
                                *activity_tags,
                                *equality.premises,
                                *(f"range {r}" for r in equality.ranges),
                                *(f"solved {t}" for t in equality.solved),
                            ),
                        )
                else:
                    name = proxies[i, j]
                    s.add_premise([args[j], "-", name], tag=tag)
                s.add_range(name, 0, top, tag=tag)
                added += 1
        total += added
        if not added:
            return total
        s.propagate()
        if equations:
            _table_equations(s, equations)


def _lookup_tag(s, ref, bi, i, fact, activity_tags=()):
    tag = f"{ref.label}:lookup-range:b{i}:{fact}"
    sizes = _tuple_sizes(ref, bi["id"])
    if sizes is not None:
        tag += f":tuple={sizes[0]}x{sizes[1]}"
    # Record the solved equations used to establish activity, width/opcode,
    # and the argument's rewritten form.
    read = set().union(*(variables(e) for e in [bi["mult"], *bi["args"]]))
    under = tuple(
        sorted(
            set(activity_tags)
            | set(s._solved_tags(s.table.var(n) for n in sorted(read)))
        )
    )
    return tag + " under " + ", ".join(under) if under else tag


def _table_equations(s, equations):
    """Check table-derived aliases, keeping powdr's hint counters separate.

    The new polynomial premise is trusted from the active reference table;
    replacement still goes through the generic checked-equation interface.
    These are not powdr hints, so its reporting counters/log are restored.
    """
    counters = (
        "solved_accepted",
        "solved_agreed",
        "solved_rejected",
        "solved_rechecks",
        "solved_on_retry",
    )
    before = {name: getattr(s, name) for name in counters}
    log_end = len(s.solved_log)
    try:
        s.add_solved_all(equations)
    finally:
        for name, value in before.items():
            setattr(s, name, value)
        del s.solved_log[log_end:]


def _powdr_hints(s, equations):
    """Keep span elimination for final queries rather than each bulk hint.

    Most rejected hints need buses, and searching their polynomial spans
    repeatedly is expensive. N/S and domain rules still check every hint;
    enabling L again before lookup closure and obligations loses no proof
    rule there. The policy affects completeness/cost, never soundness.
    """
    enabled = s._use_linear_combinations
    s._use_linear_combinations = False
    try:
        return s.add_solved_all(equations)
    finally:
        s._use_linear_combinations = enabled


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
    _powdr_hints(s, pending)
    # add_solved_all also counts retries within this batch. These equations
    # were all rejected in an earlier batch, so count each new acceptance once.
    s.solved_on_retry = retried + s.solved_accepted - accepted
    latest = s.solved_log[before:]
    del s.solved_log[before:]
    for entry in latest:
        s.solved_log[by_tag[entry[0]]] = entry
