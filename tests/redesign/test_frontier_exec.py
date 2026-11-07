"""Case inventories must justify their exact rewrite/model classification."""

from experiments.no_smt.frontier_exec import audit_exec_block
from src.redesign.execution_interface import ORDERED_MODEL


def test_small_execution_case_has_direct_contract_certificate():
    result = audit_exec_block("2099544")
    assert result["completeness_discharged"] and result["soundness_discharged"]
    assert result["model_checks_passed"] and not result["remaining"]
    assert len(result["cases"]) == 1
    case = result["cases"][0]
    assert case["family"] == "timestamp-link"
    assert case["decision"] == "implement-in-redesign"
    assert case["requires_reference_model"] == ORDERED_MODEL
    assert case["certificate"]["rule"] == "normalize"
    assert any("CONTRACT:EXEC_ORDERED:" in t for t in case["certificate"]["premises"])


def test_multiple_execution_cases_are_exhaustively_matched():
    result = audit_exec_block("2099512")
    cases = result["cases"]
    assert len(cases) == 4
    assert len({c["obligation"] for c in cases}) == len(cases)
    assert all(
        c["matching_contract_tags"] and c["family"] == "timestamp-link" for c in cases
    )
    assert result["completeness_discharged"] and result["soundness_discharged"]
