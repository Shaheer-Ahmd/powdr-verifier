"""Builds the PolySolver for one direction. The only place the sweep makes one."""

from __future__ import annotations

from src.polysolver import Expr, PolySolver, VarTable

from . import lookups
from .circuit import MEMORY_BUS, Circuit
from .execution import execution_facts

HINT_TAG = "hint:"  # tag prefix of powdr's substitutions, in verdicts and solved_log


def reference_solver(
    table: VarTable,
    ref: Circuit,
    use_ranges: bool = True,
    hints: list[tuple[str, Expr]] = (),
    constants: bool = False,
    one_hot: bool = True,
    case_split: bool = True,
    nowrap_pins: bool = True,
    use_lookup_ranges: bool = True,
    use_lookup_facts: bool = True,
    entry_pc: int | None = None,
    trust_execution: bool = True,
    program: dict[int, tuple[int, ...]] | None = None,
    use_program_facts: bool = True,
    integer_bounds: bool = True,
    nonzero_factors: bool = True,
    range_transfer: bool = True,
    query_split: bool = True,
    gated_ranges: bool = True,
    query_split_forks: bool = True,
    case_hull: bool = True,
    trust_x0: bool = True,
) -> PolySolver:
    """Premises and ranges from the reference side only (the polarity rule).

    The solver first propagates: it derives domains from the premises and
    pins what they decide, with ``constants`` from a premise x - c, with
    ``one_hot`` from booleanity, flag groups and selectors.
    ``hints`` are candidate solved equations x = t over reference columns,
    given to the solver in one call and tried in order. The solver keeps
    only those that follow from what it knows (a hint equal to a pin is kept
    too), runs D and O after each one it keeps, and tries a rejected hint
    again when something it reads changes. A hint rejected in the end costs
    completeness only. The hints come before rule NZ''s own equations: they
    get the first choice of which variable to replace (also with no hints,
    the call is made, so NZ' can propose). With ``case_split``, a hint about a variable with
    three values that the check cannot decide gets a case split over the
    variable's group (rule C). With ``nowrap_pins``, a premise that is a sum
    of ranged variables that cannot wrap pins each of them to 0 (rule S').
    With ``integer_bounds``, a linear premise over ranged variables that
    cannot wrap holds over the integers, and narrows each variable's range
    (rule IB).
    With ``nonzero_factors``, a premise's factor whose interval holds no
    multiple of p is nonzero, so the product of its other factors is 0, and
    the factor goes into the nonzero index (rule NZ).
    With ``range_transfer``, an accepted hint x = t carries x's range or
    set over to t (rule RT).
    With ``query_split``, a query that no other rule decides is checked in
    every case of its variables' finite sets (rule QC, a query rule).
    With ``gated_ranges``, a lookup's bound whose multiplicity is not a known
    constant is kept as mult != 0 => the bound, and holds once the solver
    shows mult nonzero (rule GR).
    With ``query_split_forks``, a case of rule QC that the cheap check
    misses is checked in a fork with the query's finite-set variables fixed
    (QC's fork tier).
    With ``case_hull``, a hint the check rejects gets rule H: a variable of
    it with no range, tied by premises to variables with finite sets, gets
    the hull of the ranges those premises give in every case of their group.
    The reference's own lookups hold for every witness (they are part of
    the reference circuit); lookups.assume reads them by their cases:
    ``use_lookup_ranges`` takes their bounds as ranges (on a bare variable,
    or on a fresh name for an expression; gated, if the multiplicity is not
    a known nonzero constant), ``use_lookup_facts`` their identities as
    premises, gated by the multiplicity (M4i).
    ``use_ranges``: a memory receive's data limbs are bytes (trusted,
    MEMORY_RECV_BYTES), once its multiplicity is known to be -1. In Before
    that is -(sum of opcode flags), -1 only after the flags are pinned, so
    lookups.assume reads the receives with the lookups (memory_cases), in
    the loop that propagates.
    ``trust_x0``: a receive from register x0 reads 0 (trusted: x0 is never
    written, as powdr assumes too), once the receive is known to be active.
    ``trust_execution`` adds the APC execution assumption (execution.py):
    entry at ``entry_pc``, every instruction runs, and each execution-bus
    send equals the next receive. These are trusted, not derived.
    ``use_program_facts`` (needs ``program``, the trusted PcLookup table):
    once a reference PcLookup's pc is known, the program's row at that pc
    gives mult * (arg - row) = 0 per argument (lookups.assume, which
    repeats while facts make new pcs known).
    """
    s = PolySolver(
        table,
        declared=ref.columns,
        constants=constants,
        one_hot=one_hot,
        case_split=case_split,
        nowrap_pins=nowrap_pins,
        integer_bounds=integer_bounds,
        nonzero_factors=nonzero_factors,
        range_transfer=range_transfer,
        query_split=query_split,
        gated_ranges=gated_ranges,
        query_split_forks=query_split_forks,
        case_hull=case_hull,
    )
    for i, c in enumerate(ref.constraints):
        s.add_premise(c, tag=f"{ref.label}:c{i}")
    if trust_execution:
        for name, e in execution_facts(ref, entry_pc, s.p):
            s.add_premise(e, tag=f"{ref.label}:exec:{name}")
    s.propagate()
    # The reference's lookups, read by lookups.cases: identities as premises,
    # bounds as ranges, PcLookup rows from the trusted program.
    lookups.assume(
        s,
        ref.label,
        ref.stateless,
        ranges=use_lookup_ranges,
        facts=use_lookup_facts,
        program=program if use_program_facts and program else None,
        memory=[bi for bi in ref.bus_interactions if bi["id"] == MEMORY_BUS],
        memory_ranges=use_ranges,
        trust_x0=trust_x0,
    )
    # Always, even with no hints: add_solved_all is where rule NZ' proposes
    # its own equations, after the caller's (an empty list is "no hints").
    s.add_solved_all([(x, t, f"{HINT_TAG}{x}") for x, t in hints])
    return s

