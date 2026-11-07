"""Conservative equality check of the two stateful traffic expressions.

Group interactions by their bus and normalized arguments, then prove equality
of the summed multiplicities in every group. This also checks exact cancelling
send/receive pairs. Proposed groups are checked with implies_equal; neither
normal-form equality nor a proposed correspondence is an extra premise.

This deliberately does not infer memory forwarding, x0 values, timestamp
ordering, or rely/guarantee facts. When traffic needs those arguments it stays
undecided. Every unknown bus is included, rather than silently ignored.
"""

from __future__ import annotations

from collections import defaultdict

from src.polysolver import Implied, Opaque, PolySolver, variables

from .circuit import STATELESS_BUSES, Circuit, interaction_columns
from .mapping import Mapping, _compose, _recipe_def
from .sweep import Obligation


def _stateless_ids(circuit):
    return STATELESS_BUSES | getattr(circuit, "tuple_tables", {}).keys()


def complete_mapping(
    ref: Circuit,
    cand: Circuit,
    subs: dict,
    mapping: Mapping,
    solver: PolySolver | None = None,
) -> None:
    """Extend the same witness to columns that occur only in stateful traffic."""
    defs = solver.make_defs(mapping.defs) if solver else None
    needed = set()
    for bi in cand.bus_interactions:
        if bi["id"] in _stateless_ids(cand) or bi["mult"] == 0:
            continue
        if (
            solver
            and solver.normal_form(bi["mult"], defs) == ()
            and isinstance(solver.implies(bi["mult"], defs), Implied)
        ):
            continue
        needed |= interaction_columns(bi)
    for col in sorted(needed - ref.columns - mapping.defs.keys() - mapping.unmapped):
        rhs = _compose(col, subs, ref, set())
        if rhs is None:
            recipes = cand.derived.get(col, [])
            rhs = _recipe_def(recipes[0]) if recipes else None
        if rhs is None or isinstance(rhs, Opaque) or not variables(rhs) <= ref.columns:
            mapping.unmapped.add(col)
            mapping.unmapped_reason[col] = "stateful mapping missing"
        else:
            mapping.defs[col] = rhs
            mapping.source[col] = "stateful substitution"


def check_traffic(ref: Circuit, cand: Circuit, mapping: Mapping, solver: PolySolver):
    """Return explicit obligations for every group of stateful interactions."""
    defs = solver.make_defs(mapping.defs)
    groups = defaultdict(lambda: [[], []])
    obligations = []
    normal = {}

    def frozen(e):
        return tuple(frozen(x) for x in e) if isinstance(e, list) else e

    def nf(e):
        k = frozen(e)
        if k not in normal:
            normal[k] = solver.normal_form(e, defs)
        return normal[k]

    for side, circuit in enumerate((ref, cand)):
        for i, bi in enumerate(circuit.bus_interactions):
            if bi["id"] in _stateless_ids(circuit):
                continue
            name = f"{circuit.label}:io{i}"
            try:
                if nf(bi["mult"]) == () and isinstance(
                    solver.implies(bi["mult"], defs), Implied
                ):
                    continue
                if interaction_columns(bi) & mapping.unmapped:
                    obligations.append(
                        Obligation(
                            name,
                            "undecided",
                            "stateful column has no witness",
                            reason="stateful: mapping missing",
                            kind="stateful",
                        )
                    )
                    continue
                key = tuple(nf(a) for a in bi["args"])
                if any(k is None for k in key):
                    obligations.append(
                        Obligation(
                            name,
                            "undecided",
                            "stateful args not polynomial",
                            reason="stateful: normalization failed",
                            kind="stateful",
                        )
                    )
                    continue
            except LookupError:
                obligations.append(
                    Obligation(
                        name,
                        "undecided",
                        "stateful column has no definition",
                        reason="stateful: mapping missing",
                        kind="stateful",
                    )
                )
                continue
            groups[(bi["id"], key)][side].append(bi)

    def total(interactions):
        value = 0
        for bi in interactions:
            value = [value, "+", bi["mult"]]
        return value

    for i, ((bus, _), (left, right)) in enumerate(groups.items()):
        name = f"{cand.label}:traffic{i}"
        # Reference names are declared and candidate-only names use defs, so
        # the same Defs is valid for comparisons between either side.
        rep = (left or right)[0]
        proof = []
        for bi in left + right:
            for x, y in zip(rep["args"], bi["args"]):
                if x != y:  # reflexivity needs no premise or normalization
                    proof.append(solver.implies_equal(x, y, defs))
        left_mult, right_mult = total(left), total(right)
        if left_mult != right_mult:
            proof.append(solver.implies_equal(left_mult, right_mult, defs))
        ok = all(isinstance(v, Implied) for v in proof)
        tags = sorted(
            {
                t
                for v in proof
                if isinstance(v, Implied)
                for t in (*v.premises, *v.solved)
            }
        )
        obligations.append(
            Obligation(
                name,
                "traffic-equality" if ok else "undecided",
                f"bus {bus}; {len(left)} reference, {len(right)} candidate; "
                + ", ".join(tags),
                reason="" if ok else "stateful: traffic differs",
                kind="stateful",
            )
        )
    return obligations
