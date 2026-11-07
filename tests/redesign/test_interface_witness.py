"""A piecewise witness is accepted only after every full candidate replay."""

import json

from src.redesign.circuit import Circuit, load_step, load_substitutions
from src.redesign.interface import check_with_interface
from src.redesign.interface_witness import finish_soundness_witness


def small_pair(bad_recipe=False):
    before = Circuit.from_machine(
        "before",
        {
            "constraints": [["m", "*", ["m", "-", 1]], ["m", "*", "b"]],
            "bus_interactions": [{"id": 3, "mult": 1, "args": ["b", 8]}],
        },
    )
    after = Circuit.from_machine(
        "after",
        {
            "constraints": [["m", "*", ["m", "-", 1]]],
            "bus_interactions": [{"id": 3, "mult": 1, "args": ["b", 8]}],
            "derived_columns": [
                [
                    False,
                    "m",
                    {
                        "IfEqZero": [
                            "b",
                            {"Constant": 0 if bad_recipe else 1},
                            {"Constant": 1 if bad_recipe else 0},
                        ]
                    },
                ]
            ],
        },
    )
    return before, after


def test_complete_join_preserves_original_goal_count_and_names():
    before, after = small_pair()
    (original,) = check_with_interface(
        before, after, {}, ["soundness"], witness_fallback=False
    )
    assert not original.verified
    names = [(o.kind, o.name) for o in original.obligations]
    result = finish_soundness_witness(original, before, after, {}, {})
    assert result is original and result.verified
    assert [(o.kind, o.name) for o in result.obligations] == names
    assert result.witness_view["all_candidate_goals_rechecked"]
    assert result.witness_view["leaf_count"] == 2
    assert all(branch["verified"] for branch in result.witness_view["branches"])


def test_one_failed_leaf_keeps_the_original_report_unchanged():
    before, after = small_pair(bad_recipe=True)
    (original,) = check_with_interface(
        before, after, {}, ["soundness"], witness_fallback=False
    )
    obligations = list(original.obligations)
    result = finish_soundness_witness(original, before, after, {}, {})
    assert result is original and not result.verified
    assert result.obligations == obligations
    assert not getattr(result, "witness_view", None)


def test_real_rule_based_shared_markers_close_under_one_piecewise_witness():
    for block, count, max_leaves in (("2104736", 277, 36), ("2106368", 543, 6)):
        before = load_step("keccak", block, "008")
        after = load_step("keccak", block, "009")
        (report,) = check_with_interface(
            before, after, load_substitutions("keccak", block), ["soundness"]
        )
        assert report.verified
        assert len(report.obligations) == count
        assert 1 <= report.witness_view["leaf_count"] <= max_leaves
        assert report.witness_view["all_candidate_goals_rechecked"]
        assert json.loads(json.dumps(report.witness_view))[
            "all_candidate_goals_rechecked"
        ]
