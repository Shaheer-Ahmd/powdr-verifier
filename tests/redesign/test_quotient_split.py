"""Completeness: a QuotientOrZero column is read by PolySolver's rule Q."""
from src.polysolver import Quotient
from src.redesign.check import check


def test_inverse_of_sum_is_discharged_by_rule_q():
    # rule_based adds free_var_64 := QuotientOrZero(cmp, a0 + a1 + a2 + a3) and
    # the constraint (a0 + ... + a3)*free_var_64 - cmp. Where the sum is 0, the
    # bytes are 0 (rule S'), so the is-zero gadget's cmp is 0.
    (cmp,) = check("keccak", "2105468", "008", "009", ("completeness",))
    assert isinstance(cmp.mapping.defs["free_var_64@64"], Quotient)
    (ob,) = [o for o in cmp.obligations if o.name == "009_rule_based:c7"]
    assert ob.rung == "quotient-split"
    assert "assume free_var_64@64's denominator = 0" in ob.detail


def test_squared_sum_stays_undecided():
    # The squared-difference gadget: S = sum (a_i - b_i)^2 has no ranged
    # summands, so the d = 0 fork pins nothing (nonlinear no-wrap, not built).
    (cmp,) = check("keccak", "2103472", "047", "048", ("completeness",))
    reasons = {o.reason for o in cmp.obligations if o.rung == "undecided"}
    assert "opaque QuotientOrZero" in reasons
