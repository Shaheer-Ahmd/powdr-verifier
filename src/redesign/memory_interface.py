"""Solver-free plans for the redesign's memory interface (M5).

Equal-size memory lists are paired by position. A removal is accepted only
when a reference-side prefix matching proves that every removed active row
belongs to a unique interior send/receive pair. Pairing proposals use only
direction and timestamp, never data or pointers.

The memory model is the interface model in verifier-redesign.typ: one entry
and one exit per concrete memory cell, receives consume earlier records,
and a forced receive consumes its send's whole tuple. The timestamp bounds
are the old encoder's named 29-bit clock-web contract. They are explicit in
the plan. No matching choice, extracted algebraic claim, or optimizer hint
is an unchecked premise.

``Analysis`` supplies proposals only. Directions and clock gaps are checked
through PolySolver; integer gap/recv claims also require independently
reconstructed no-wrap windows. This module never imports the old symbolic
SMT forcing engine, whose dependency on z3 would defeat a no-SMT plan.
"""

from __future__ import annotations

import bisect
from collections import defaultdict, deque
from dataclasses import dataclass, field

from src.lens.canon import CanonError, canon_value
from src.membus.facts import TS_MAX, Assumption, Gap, RecvUpper
from src.membus.linform import linform
from src.membus.rules import Analysis
from src.polysolver import Expr, Implied, PolySolver, VarTable

from .adapter import _table_equations, reference_solver
from .circuit import MEMORY_BUS, Circuit

MEMORY_CHAIN = "MEMORY_INTERFACE: deterministic cell chains with one entry and exit"
TIMESTAMP_BOUND = "TS_BOUND: structurally recognized clock-web seeds lie in [0,2^29)"


@dataclass(frozen=True)
class MemoryIssue:
    code: str
    message: str
    ordinals: tuple[int, ...] = ()


@dataclass(frozen=True)
class MemoryProof:
    kind: str
    statement: str
    support: tuple[str, ...] = ()
    integer_window: tuple[int, int] | None = None


@dataclass(frozen=True)
class InteriorPair:
    send: int
    recv: int
    address_space: int
    key: int | str


@dataclass
class MemoryPlan:
    """Ordinals index each circuit's memory-only interaction list."""

    kept_pairs: list[tuple[int, int]] = field(default_factory=list)
    interior_pairs: list[InteriorPair] = field(default_factory=list)
    inert_before: list[int] = field(default_factory=list)
    inert_after: list[int] = field(default_factory=list)
    issues: list[MemoryIssue] = field(default_factory=list)
    proofs: list[MemoryProof] = field(default_factory=list)
    assumptions: set[str] = field(default_factory=set)
    mode: str = "position"

    @property
    def supported(self) -> bool:
        return not self.issues

    def interior_equalities(
        self, before: Circuit, *, partial: bool = False
    ) -> list[tuple[Expr, str]]:
        """Reference tuple consequences of independently certified interior pairs.

        ``partial`` exposes already certified cells despite an unsupported
        different cell, only in the explicit reference-read compilation mode.
        Removal plans remain all-or-nothing.
        """
        if not self.supported and not (partial and self.mode == "reference-read-facts"):
            return []
        rows = memory_rows(before)
        out = []
        for pair in self.interior_pairs:
            send, recv = rows[pair.send], rows[pair.recv]
            for slot, (x, y) in enumerate(zip(send["args"], recv["args"], strict=True)):
                tag = (
                    f"{before.label}:memory-interior:s{pair.send}:r{pair.recv}:a{slot}"
                )
                out.append(([x, "-", y], tag))
        return out


def memory_rows(circuit: Circuit) -> list[dict]:
    return [bi for bi in circuit.bus_interactions if bi["id"] == MEMORY_BUS]


def _support(proof: Implied) -> tuple[str, ...]:
    return tuple(
        sorted(
            {
                *proof.premises,
                *proof.solved,
                *(f"range {name}" for name in proof.ranges),
            }
        )
    )


def _constant(solver: PolySolver, expression) -> int | None:
    nf = solver.normal_form(expression)
    if nf == ():
        return 0
    if nf is not None and len(nf) == 1 and nf[0][0] == ():
        return nf[0][1]
    return None


def _kind(solver, expression):
    value = _constant(solver, expression)
    if value not in (0, 1, solver.p - 1):
        return None
    proof = solver.implies_equal(expression, value)
    return (value, proof) if isinstance(proof, Implied) else None


def _raw(circuit):
    return {
        "constraints": circuit.constraints,
        "bus_interactions": circuit.bus_interactions,
    }


def _integer_window(solver, coefficients, constant):
    lo = hi = constant
    support = set()
    interval = getattr(solver, "interval", None)
    if interval is None:
        return None
    for name, coefficient in coefficients:
        bound = interval(name)
        if bound is None:
            return None
        values = coefficient * bound.lo, coefficient * bound.hi
        lo += min(values)
        hi += max(values)
        support.update(bound.support)
    return lo, hi, support


def _checked_gap(solver, gap: Gap):
    q = [gap.later, "-", [gap.earlier, "+", gap.gap]]
    proof = solver.implies(q)
    window = _integer_window(solver, ((gap.later, 1), (gap.earlier, -1)), -gap.gap)
    if not isinstance(proof, Implied) or window is None:
        return None
    lo, hi, used = window
    if not -solver.p < lo <= 0 <= hi < solver.p:
        return None
    return MemoryProof(
        "integer-gap", str(gap), tuple(sorted(used | set(_support(proof)))), (lo, hi)
    )


def _checked_upper(solver, analysis, upper: RecvUpper):
    """Reconstruct d=sum(nonnegative limbs) from an extracted source.

    Field equality is checked by the polynomial solver. The complete signed
    integer window must contain no nonzero multiple of p. Merely trusting the
    extractor's positive limb coefficients or bounds would not be sufficient.
    """
    d = [[upper.fs, "+", upper.const], "-", upper.pv]
    for source in upper.sources:
        if source.kind != "constraint":
            continue
        body, _ = analysis._ungate_lessthan(
            analysis.machine["constraints"][source.index]
        )
        lf = linform(body)
        if (
            lf is None
            or lf.coeff(upper.fs) != 1
            or lf.coeff(upper.pv) != -1
            or lf.const != upper.const
        ):
            continue
        rest = [
            (name, -coefficient)
            for name, coefficient in lf.items()
            if name not in (upper.fs, upper.pv)
        ]
        if any(coefficient <= 0 for _, coefficient in rest):
            continue
        rhs = 0
        nonnegative = True
        used = set()
        for name, coefficient in rest:
            bound = solver.interval(name)
            if bound is None or bound.lo < 0:
                nonnegative = False
                break
            used.update(bound.support)
            rhs = [rhs, "+", [coefficient, "*", name]]
        if not nonnegative:
            continue
        proof = solver.implies([d, "-", rhs])
        if not isinstance(proof, Implied):
            continue
        window = _integer_window(solver, lf.coeffs, lf.const)
        if window is None:
            continue
        lo, hi, ranged = window
        if not -solver.p < lo <= 0 <= hi < solver.p:
            continue
        return MemoryProof(
            "recv-upper",
            str(upper),
            tuple(sorted(used | ranged | set(_support(proof)))),
            (lo, hi),
        )
    return None


def _timestamp_slot(expression):
    lf = linform(expression)
    if lf is None or len(lf.coeffs) != 1 or lf.coeffs[0][1] != 1:
        return None
    return lf.coeffs[0][0], lf.const


def _clock_offsets(gaps):
    graph = defaultdict(list)
    for gap in gaps:
        graph[gap.earlier].append((gap.later, gap.gap))
        graph[gap.later].append((gap.earlier, -gap.gap))
    values, components = {}, {}
    for root in sorted(graph):
        if root in values:
            continue
        rel, todo = {root: 0}, deque([root])
        while todo:
            current = todo.popleft()
            for nxt, shift in graph[current]:
                value = rel[current] + shift
                if nxt in rel and rel[nxt] != value:
                    return None
                if nxt not in rel:
                    rel[nxt] = value
                    todo.append(nxt)
        base = min(rel.values())
        component = len(set(components.values()))
        for name, value in rel.items():
            values[name], components[name] = value - base, component
    return values, components


def _same_timestamp_key(solver, row, kind):
    space = _constant(solver, row["args"][0])
    if space is None:
        return None
    try:
        return space, kind, canon_value(row["args"][-1])
    except CanonError:
        nf = solver.normal_form(row["args"][-1])
        return None if nf is None else (space, kind, nf)


def plan_memory(
    before: Circuit,
    after: Circuit,
    solver: PolySolver | None = None,
    *,
    allow_timestamp_bounds: bool = True,
    certify_all: bool = False,
) -> MemoryPlan:
    """Prepare the M5 memory interface, without invoking any SMT solver.

    ``solver`` must contain only Before's constraints/consequences. The
    planner may add explicitly reported timestamp seed ranges to that store,
    but never the interior equalities themselves. The caller adds those only
    after checking ``plan.supported``. Soundness uses this same Before plan
    in reverse; it does not invent After-side read-from assumptions.

    ``certify_all`` is the reference-read kernel API: pass an empty After
    circuit, and inspect every active source cell. Boundary rows are retained
    semantically, while every forced interior tuple equality is returned.
    Other cells may decline without invalidating the returned certificates;
    use ``interior_equalities(before, partial=True)`` explicitly for those.
    """
    plan = MemoryPlan()
    left, right = memory_rows(before), memory_rows(after)
    if any(len(row.get("args", ())) != 7 for row in (*left, *right)):
        plan.issues.append(
            MemoryIssue("memory-arity", "only four-byte memory rows are supported")
        )
        return plan
    if len(left) == len(right) and not certify_all:
        plan.kept_pairs = list(zip(range(len(left)), range(len(right)), strict=True))
        return plan
    plan.mode = "reference-read-facts" if certify_all else "certified-removal"
    solver = solver or reference_solver(VarTable(), before, constants=True)
    after_solver = reference_solver(VarTable(), after, constants=True)
    kinds = []
    for circuit, rows, store in ((before, left, solver), (after, right, after_solver)):
        current = []
        for ordinal, row in enumerate(rows):
            result = _kind(store, row["mult"])
            if result is None:
                plan.issues.append(
                    MemoryIssue(
                        "symbolic-multiplicity",
                        f"{circuit.label}: unresolved row {ordinal}",
                        (ordinal,),
                    )
                )
                current.append(None)
            else:
                value, proof = result
                current.append(value)
                plan.proofs.append(
                    MemoryProof(
                        "multiplicity",
                        f"{circuit.label}:m{ordinal}={value}",
                        _support(proof),
                    )
                )
        kinds.append(current)
    if plan.issues:
        return plan
    before_kinds, after_kinds = kinds
    # Match only active rows. Inert rows assert no memory request and have no
    # interface field obligations or need for an arbitrary timestamp match.
    plan.inert_before = [i for i, k in enumerate(before_kinds) if k == 0]
    plan.inert_after = [i for i, k in enumerate(after_kinds) if k == 0]
    indexes = []
    matching_inputs = (
        ()
        if certify_all
        else (
            (before.label, left, before_kinds, solver),
            (after.label, right, after_kinds, after_solver),
        )
    )
    for label, rows, ks, store in matching_inputs:
        index = {}
        for i, (row, kind) in enumerate(zip(rows, ks, strict=True)):
            if not kind:
                continue
            key = _same_timestamp_key(store, row, kind)
            if key is None or key in index:
                plan.issues.append(
                    MemoryIssue(
                        "ambiguous-timestamp",
                        f"{label}: active timestamp identity is missing or duplicated",
                        (i,),
                    )
                )
            else:
                index[key] = i
        indexes.append(index)
    if plan.issues:
        return plan
    before_index, after_index = ({}, {}) if certify_all else indexes
    for key, ordinal in after_index.items():
        if key not in before_index:
            plan.issues.append(
                MemoryIssue(
                    "added-memory-row",
                    f"After memory row {ordinal} has no Before timestamp partner",
                    (ordinal,),
                )
            )
        else:
            plan.kept_pairs.append((before_index[key], ordinal))
    if plan.issues:
        return plan
    kept = {i for i, _ in plan.kept_pairs}
    removed = set(range(len(left))) - kept - set(plan.inert_before)
    if not removed:
        return plan
    if not allow_timestamp_bounds:
        plan.issues.append(
            MemoryIssue(
                "timestamp-contract",
                "forced removal requires the explicit 29-bit timestamp contract",
            )
        )
        return plan
    analysis = Analysis(_raw(before), assume_is_valid=False)
    expected_kind = {0: "disabled", 1: "send", solver.p - 1: "recv"}
    if any(
        analysis.kinds.get(i) is None or analysis.kinds[i].kind != expected_kind[kind]
        for i, kind in enumerate(before_kinds)
    ):
        plan.issues.append(
            MemoryIssue(
                "kind-extraction-mismatch",
                "timestamp seed roles disagree with independently checked memory multiplicities",
            )
        )
        return plan
    # Grant only the exact named seed/backward ranges in the recognized
    # timestamp web. Forward bounds remain generic derived consequences.
    for name, bound in analysis.ts_domain[2].items():
        if Assumption.TS_BOUND in bound.assumptions and (bound.lo, bound.hi) == (
            0,
            TS_MAX,
        ):
            solver.add_range(
                name, 0, TS_MAX - 1, tag=f"{before.label}:ASSUMPTION:TS_BOUND:{name}"
            )
    solver.propagate()
    plan.assumptions.add(TIMESTAMP_BOUND)
    verified_gaps = []
    for gap in analysis.gaps:
        proof = _checked_gap(solver, gap)
        if proof is not None:
            verified_gaps.append(gap)
            plan.proofs.append(proof)
    if verified_gaps:
        # Each direct equation was checked above. Installing the aliases is
        # still through the ordinary checked-equation interface; it avoids
        # asking a bounded span search to rediscover a clock chain hundreds
        # of links long when an R2 source uses its shared base.
        _table_equations(
            solver,
            [
                (
                    gap.later,
                    [gap.earlier, "+", gap.gap],
                    f"{before.label}:checked-clock-gap:{gap.later}",
                )
                for gap in verified_gaps
            ],
        )
    offsets = _clock_offsets(verified_gaps)
    if offsets is None:
        plan.issues.append(
            MemoryIssue("clock-conflict", "checked timestamp gaps disagree")
        )
        return plan
    times, components = offsets
    # A singleton send clock has no Gap edge but supplies a valid component.
    for row, kind in zip(left, before_kinds, strict=True):
        slot = _timestamp_slot(row["args"][-1])
        if kind == 1 and slot and slot[0] not in times:
            times[slot[0]] = 0
            components[slot[0]] = len(set(components.values()))
    send_components = {
        components.get(slot[0])
        for row, kind in zip(left, before_kinds, strict=True)
        if kind == 1 and (slot := _timestamp_slot(row["args"][-1]))
    }
    if len(send_components) != 1 or None in send_components:
        plan.issues.append(
            MemoryIssue(
                "clock-component", "active send clocks lack a checked common base"
            )
        )
        return plan
    component = next(iter(send_components))
    upper = {}
    for witness, facts in analysis.recv_uppers.items():
        options = []
        for fact in facts:
            if fact.fs not in times or components[fact.fs] != component:
                continue
            proof = _checked_upper(solver, analysis, fact)
            if proof is not None:
                options.append(times[fact.fs] + fact.const)
                plan.proofs.append(proof)
        if options:
            upper[witness] = min(options)
    cells = defaultdict(list)
    space_rows = defaultdict(list)
    for i, (row, kind) in enumerate(zip(left, before_kinds, strict=True)):
        if kind == 0:
            continue
        space = _constant(solver, row["args"][0])
        key = _constant(solver, row["args"][1])
        if space is None:
            plan.issues.append(
                MemoryIssue(
                    "symbolic-address-space",
                    "active memory space is not proved constant",
                    (i,),
                )
            )
            continue
        space_proof = solver.implies_equal(row["args"][0], space)
        if not isinstance(space_proof, Implied):
            plan.issues.append(
                MemoryIssue(
                    "address-space-proof",
                    "constant address space proposal failed polynomial checking",
                    (i,),
                )
            )
            continue
        plan.proofs.append(
            MemoryProof(
                "constant-address-space", f"m{i}:AS{space}", _support(space_proof)
            )
        )
        space_rows[space].append(i)
        if key is None:
            continue
        address_proofs = [
            solver.implies_equal(row["args"][0], space),
            solver.implies_equal(row["args"][1], key),
        ]
        if not all(isinstance(proof, Implied) for proof in address_proofs):
            plan.issues.append(
                MemoryIssue(
                    "address-key-proof",
                    "constant address proposal failed polynomial checking",
                    (i,),
                )
            )
            continue
        plan.proofs.append(
            MemoryProof(
                "constant-address",
                f"m{i}:AS{space}/{key}",
                tuple(
                    sorted({tag for proof in address_proofs for tag in _support(proof)})
                ),
            )
        )
        # One symbolic pointer could alias a constant cell, so this first
        # fast path is limited to spaces in which every active key is constant.
        cells[space, key].append(i)
    # An unresolved space may be any of the known spaces. Dropping that row
    # from the grouping could falsely make a cell's local matching unique;
    # partial source facts therefore cannot survive this global ambiguity.
    if any(
        issue.code in {"symbolic-address-space", "address-space-proof"}
        for issue in plan.issues
    ):
        return plan
    symbolic_spaces = {
        _constant(solver, row["args"][0])
        for row, kind in zip(left, before_kinds, strict=True)
        if kind and _constant(solver, row["args"][1]) is None
    }
    for (space, key), ordinals in sorted(cells.items()):
        if not removed.intersection(ordinals):
            continue
        if space in symbolic_spaces:
            continue
        sends, recvs = [], []
        valid = True
        for i in ordinals:
            slot = _timestamp_slot(left[i]["args"][-1])
            if slot is None:
                valid = False
                break
            name, offset = slot
            bound = solver.interval(name)
            if bound is None or bound.lo + offset < 0 or bound.hi + offset >= solver.p:
                valid = False
                break
            plan.proofs.append(
                MemoryProof(
                    "timestamp-lift",
                    f"m{i}:{name}+{offset} is its nonwrapping field value",
                    tuple(sorted(bound.support)),
                    (bound.lo + offset, bound.hi + offset),
                )
            )
            if before_kinds[i] == 1:
                if name not in times or components[name] != component:
                    valid = False
                    break
                sends.append((times[name] + offset, i))
            else:
                if name not in upper:
                    valid = False
                    break
                recvs.append((upper[name] + offset, i))
        if not valid:
            plan.issues.append(
                MemoryIssue(
                    "integer-time-proof",
                    f"cell {space}/{key} lacks checked timestamp or recv bounds",
                    tuple(ordinals),
                )
            )
            continue
        sends.sort()
        if len(sends) != len(recvs) or len({t for t, _ in sends}) != len(sends):
            plan.issues.append(
                MemoryIssue(
                    "nonunique-cell",
                    f"cell {space}/{key} is unbalanced or has duplicate send times",
                    tuple(ordinals),
                )
            )
            continue
        cutoffs = sorted(
            (bisect.bisect_right([t for t, _ in sends], t), i) for t, i in recvs
        )
        if [c for c, _ in cutoffs] != list(range(len(sends))):
            plan.issues.append(
                MemoryIssue(
                    "nonunique-cell",
                    f"cell {space}/{key} prefix matching is not uniquely feasible",
                    tuple(ordinals),
                )
            )
            continue
        pairs = [(sends[c - 1][1], recv) for c, recv in cutoffs if c]
        for send, recv in pairs:
            if certify_all:
                plan.interior_pairs.append(InteriorPair(send, recv, space, key))
                continue
            if send in removed or recv in removed:
                if send not in removed or recv not in removed:
                    plan.issues.append(
                        MemoryIssue(
                            "cross-boundary-removal",
                            "removed interior pair has a kept partner",
                            (send, recv),
                        )
                    )
                else:
                    plan.interior_pairs.append(InteriorPair(send, recv, space, key))
        covered = {i for pair in pairs for i in pair}
        missing = removed.intersection(ordinals) - covered
        if missing and not certify_all:
            plan.issues.append(
                MemoryIssue(
                    "removed-boundary",
                    "removed row is a boundary input/output",
                    tuple(sorted(missing)),
                )
            )
        plan.proofs.append(
            MemoryProof(
                "unique-prefix-matching",
                f"AS{space} key {key}: cutoffs {[c for c, _ in cutoffs]}",
            )
        )
    for space in sorted(s for s in symbolic_spaces if s is not None):
        ordinals = space_rows[space]
        if not removed.intersection(ordinals):
            continue
        from .memory_alias import symbolic_space_plan

        pairs, proofs, issues = symbolic_space_plan(
            solver,
            analysis,
            left,
            before_kinds,
            ordinals,
            removed.intersection(ordinals),
            times,
            components,
            component,
            upper,
            space,
            before.label,
            certify_all=certify_all,
        )
        plan.interior_pairs.extend(pairs)
        plan.proofs.extend(proofs)
        plan.issues.extend(issues)
    covered = {i for pair in plan.interior_pairs for i in (pair.send, pair.recv)}
    if removed - covered and not plan.issues and not certify_all:
        plan.issues.append(
            MemoryIssue(
                "unclassified-removal",
                "active removals were not certified",
                tuple(sorted(removed - covered)),
            )
        )
    if plan.interior_pairs:
        plan.assumptions.add(MEMORY_CHAIN)
    if any(":bytes:" in tag for proof in plan.proofs for tag in proof.support):
        plan.assumptions.add(
            "MEMBUS_BYTE: reference memory receive data are byte-valued"
        )
    plan.kept_pairs.sort()
    return plan
