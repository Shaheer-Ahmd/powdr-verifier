"""Join full interface replays under an exhaustive piecewise witness view."""

from __future__ import annotations

from dataclasses import asdict, replace

from .witness_view import check_witness_cover, plan_shared_recipe_witness


def finish_soundness_witness(report, before, after, subs, flags):
    """Replace a failed identity-witness report only after every leaf verifies.

    Each replay uses the complete candidate circuit, its stateless lookups,
    all memory and execution goals, and active-selector side checks. The
    original obligation names/counts are kept; every final verdict refers to
    the same joined piecewise witness, including previously proved goals.
    """
    if report.direction != "soundness" or report.verified:
        return report
    solver = getattr(report, "_reference_solver", None)
    if solver is None:
        return report
    plan = plan_shared_recipe_witness(after, before, solver)
    if not check_witness_cover(plan):
        return report

    from .interface import check_with_interface

    options = {
        k: v
        for k, v in flags.items()
        if k not in {"witness_fallback", "reference_ranges"}
    }
    original_keys = [(o.kind, o.name) for o in report.obligations]
    if len(set(original_keys)) != len(original_keys):
        return report
    branches = []
    assumptions = set(report.model_assumptions)
    for leaf in plan.leaves:
        (replay,) = check_with_interface(
            plan.renamed_candidate,
            after,
            {**subs, **leaf.flat_defs},
            ["soundness"],
            reference_ranges=leaf.reference_ranges,
            witness_fallback=False,
            **options,
        )
        if not replay.verified:
            return report
        verdicts = {(o.kind, o.name): o for o in replay.obligations}
        if len(verdicts) != len(replay.obligations) or set(verdicts) != set(
            original_keys
        ):
            return report
        assumptions.update(replay.model_assumptions)
        branches.append(
            {
                **asdict(leaf),
                "verified": True,
                "model_assumptions": replay.model_assumptions,
                "reference_read_certificates": [
                    {
                        **asdict(certificate),
                        "assumptions": sorted(certificate.assumptions),
                    }
                    for certificate in getattr(
                        replay, "_reference_read_certificates", ()
                    )
                ],
                "obligations": [
                    {
                        "kind": kind,
                        "name": name,
                        "rung": verdicts[kind, name].rung,
                        "detail": verdicts[kind, name].detail,
                    }
                    for kind, name in original_keys
                ],
            }
        )

    report.witness_view = {
        "kind": "bounded-recorded-recipe-witness",
        "reference": after.label,
        "candidate": before.label,
        "renames": plan.renames,
        "recipes": plan.recipes,
        "coverage_proofs": [asdict(split) for split in plan.coverage_proofs],
        "leaf_count": len(plan.leaves),
        "branches": branches,
        "all_candidate_goals_rechecked": True,
        "baseline_mapping_retained_for_diagnostics": True,
    }
    report.obligations = [
        replace(
            obligation,
            rung="piecewise-witness",
            reason="",
            cached=False,
            via_mapping=True,
            detail=f"piecewise witness: all {len(plan.leaves)} exhaustive leaves verified; "
            "see witness_view branch ledger",
        )
        for obligation in report.obligations
    ]
    report.model_assumptions = sorted(assumptions)
    return report
