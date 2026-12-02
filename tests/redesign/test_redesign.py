"""Mapping and sweep on real guest-keccak dumps, plus a synthetic mapping gap."""
import pytest

from src.polysolver import VarTable
from src.redesign.adapter import reference_solver
from src.redesign.check import check, check_step
from src.redesign.circuit import Circuit, load_step, substitute
from src.redesign.mapping import MissingDefinition
from src.redesign.sweep import hint_form

# The is-zero merge of rule_based (008 -> 009); the last five use 1 - cmp.
IS_ZERO = ["2099672", "2105000", "2105468", "2105476", "2106332",
           "2099556", "2103324", "2103880", "2105076", "2105108"]


def _by_rung(report, rung):
    return [o for o in report.obligations if o.rung == rung]


def _via_mapping(report, rung):
    return [o for o in _by_rung(report, rung) if o.via_mapping]


def test_mapping_finds_the_merged_markers():
    _, snd = check("keccak", "2106332", "008", "009")
    markers = [f"diff_inv_marker__{i}_3@{117 + i}" for i in range(4)]
    assert snd.mapping.witnesses == [(markers, "free_var_123@123")]
    assert all(snd.mapping.source[m] == "witness" for m in markers)
    assert not snd.mapping.unmapped


@pytest.mark.parametrize("block", IS_ZERO)
def test_is_zero_soundness_needs_no_solver(block):
    _, snd = check("keccak", block, "008", "009")
    assert snd.verified
    assert len(_via_mapping(snd, "normalize")) == 1  # the gadget sum, via the witness
    assert len(_by_rung(snd, "nowrap-split")) == 4  # (1 - cmp) * a_i, via byte ranges
    assert not _by_rung(snd, "undecided")


@pytest.mark.parametrize("block", IS_ZERO)
def test_is_zero_soundness_without_ranges(block):
    (snd,) = check("keccak", block, "008", "009", ("soundness",), use_ranges=False)
    assert len(_by_rung(snd, "undecided")) == 4  # exactly the four products
    assert not _by_rung(snd, "nowrap-split")


@pytest.mark.parametrize("block", IS_ZERO)
def test_is_zero_completeness(block):
    # (1 - cmp) * sum a is the sum of Before's (1 - cmp) * a_i (rule L), and
    # f * sum a - cmp with f := QuotientOrZero(cmp, sum a) splits on sum a
    # (rule I; the sum = 0 case needs rule S' to pin the bytes).
    cmp, _ = check("keccak", block, "008", "009")
    assert cmp.verified
    assert len(_by_rung(cmp, "sum")) == len(_by_rung(cmp, "cond-split")) == 1
    # Everything else the pass kept as it was, with no column of the mapping: a
    # reference constraint (rule N, or 0 once the solved equations are put in)
    # or a reference lookup (congruence).
    kept = ("normalize", "trivial", "congruence")
    rest = [o for o in cmp.obligations if o.rung not in ("sum", "cond-split")]
    assert all(o.rung in kept and not o.via_mapping for o in rest)


@pytest.mark.parametrize("block", IS_ZERO[:2])
def test_is_zero_completeness_without_nowrap_pins(block):
    # Without rules S' and IB the fork for sum a = 0 cannot pin the bytes, so
    # the quotient's zero case stays open. Rule L needs no ranges.
    (cmp,) = check("keccak", block, "008", "009", ("completeness",), use_nowrap_pins=False,
                   use_integer_bounds=False)
    assert [o.reason for o in _by_rung(cmp, "undecided")] == ["cond case not proved"]
    assert len(_by_rung(cmp, "sum")) == 1


def test_noop_step_both_directions():
    for r in check("keccak", "2099512", "014", "015"):
        assert r.verified, r.direction


def test_completeness_missing_definition_raises():
    before = Circuit.from_machine("b", {"constraints": [["x@0", "-", 1]], "bus_interactions": []})
    after = Circuit.from_machine("a", {"constraints": [["y@1", "-", "x@0"]], "bus_interactions": []})
    with pytest.raises(MissingDefinition, match="y@1"):
        check_step(before, after, subs={}, directions=("completeness",))


def test_completeness_uses_substitutions():
    before = Circuit.from_machine("b", {"constraints": [["x@0", "-", 1]], "bus_interactions": []})
    after = Circuit.from_machine("a", {"constraints": [["y@1", "-", 1]], "bus_interactions": []})
    (r,) = check_step(before, after, subs={"y@1": "z@2", "z@2": "x@0"},
                      directions=("completeness",))
    assert r.mapping.source["y@1"] == "substitution"  # composed through z@2
    assert r.verified


@pytest.mark.parametrize("block", ["2103472", "2100224"])
def test_squared_is_zero_soundness(block):
    # rule_based 047 -> 048: f * sum of x_i' - cmp, with some x_i squared.
    (snd,) = check("keccak", block, "047", "048", ("soundness",))
    assert snd.verified and not snd.mapping.unmapped
    assert len(_via_mapping(snd, "normalize")) == 1  # the gadget sum, via the witness
    markers = [c for c, s in snd.mapping.source.items() if s == "witness"]
    assert len(markers) == 4


def test_mixed_is_zero_witness():
    # 2100224 compares with a constant; its top byte is compared with 0, so
    # powdr did not square it: inv_3 := f, the others f * (a_i - const).
    (snd,) = check("keccak", "2100224", "047", "048", ("soundness",))
    f = "free_var_27529@27529"
    assert snd.mapping.defs["diff_inv_marker__3_676@27520"] == f
    others = [snd.mapping.defs[f"diff_inv_marker__{i}_676@{27517 + i}"] for i in range(3)]
    assert all(w[0] == f and w[1] == "*" for w in others)


@pytest.mark.parametrize(
    "one_hot, hints, undecided",
    [(True, (6354, 4549), 282), (False, (4285, 6618), 1150)],
    ids=["one-hot pass", "no one-hot pass"],
)
def test_opcode_flags_pinned_by_one_hot(one_hot, hints, undecided):
    # solver pass: the opcode flags follow only from booleanity, the sum of
    # the flags and the opcode selector together. The pass pins them before
    # the hints (which then agree), and the pins ungate the timestamp checks.
    # What stays undecided is in the shift chip. Rules C, IB and NZ are left
    # out: C pins the load/store flags too, IB reads the selector as a sum,
    # and NZ drops the ADD carry's nonzero factor (20 more hints b := a).
    (cmp,) = check("keccak", "2100224", "002", "003", ("completeness",),
                   use_one_hot=one_hot, use_case_split=False, use_integer_bounds=False,
                   use_nonzero_factors=False)
    assert (cmp.hints_accepted, cmp.hints_rejected) == hints
    assert cmp.counts("constraint")["undecided"] == undecided
    assert (cmp.pinned > 0) == one_hot


@pytest.mark.parametrize(
    "case_split, hints, undecided",
    [(True, (1661, 9), (8, 0)), (False, (797, 873), (8, 96))],
    ids=["rule C", "no rule C"],
)
def test_load_store_flags_pinned_by_rule_c(case_split, hints, undecided):
    # solver pass: a load/store flag is 0, 1 or 2, and only all the flag
    # premises together say which (rule C). The first flag hint of each
    # instance pins the flags; the data hints then follow by rule N, and with
    # them the lookups. Without rule C the 96 PcLookups still hold: their
    # arguments are constants in After, and rows of the block's program.
    # Rule IB is left out: it decides some of the flag sums by itself.
    (cmp,) = check("keccak", "2099828", "002", "003", ("completeness",),
                   use_case_split=case_split, use_integer_bounds=False)
    assert (cmp.hints_accepted, cmp.hints_rejected) == hints
    assert (cmp.counts("constraint")["undecided"],
            cmp.counts("bus").get("undecided", 0)) == undecided
    assert cmp.case_splits == (96 if case_split else 0)  # one search per instance


def test_load_store_flags_two_fits_agree_on():
    # 2099796 solver pass, instance 3: two flag combinations fit, (1, 0, 1, 0)
    # and (1, 1, 0, 0), both with is_load = 0. Rule C pins f0, f3 and is_load,
    # which agree, and not f1 or f2; powdr hints exactly those three. Rules IB
    # and QC are left out: IB decides 4 of the 6 constraints rule C leaves,
    # and QC the 2 that hold in both fits.
    (cmp,) = check("keccak", "2099796", "002", "003", ("completeness",),
                   use_integer_bounds=False, use_query_split=False)
    # The one lookup rule C leaves is a PcLookup, a row of the block's program.
    assert (cmp.counts("constraint")["undecided"], cmp.counts("bus")["undecided"]) == (6, 0)
    assert cmp.counts("bus")["evaluated-program"] == 1  # the rest go by congruence
    names = {h[0] for h in cmp.hints if h[1]}
    assert {"flags__0_3@136", "flags__3_3@139", "is_load_3@141"} <= names


def test_soundness_opposite_polarity_is_normalized():
    _, snd = check("keccak", "2099556", "008", "009")
    assert snd.mapping.witnesses and snd.verified


def test_byte_ranges_are_bare_receive_limbs():
    after = load_step("keccak", "2106332", "009")
    s = reference_solver(VarTable(), after)
    for x in ("a__0_3@105", "a__3_3@108"):
        assert s.interval(x)[:2] == (0, 255)
    assert reference_solver(VarTable(), after, use_ranges=False).interval("a__0_3@105") is None


@pytest.mark.parametrize(
    "t, form",
    [
        (5, "c"),
        ("y", "y"),
        (["y", "-", 4], "y + c"),
        ([256, "*", "y"], "a*y + c"),
        ([["y", "+", [256, "*", "z"]], "+", 1], "linear"),
        (["y", "*", "z"], "nonlinear"),
        ([["y", "+", 1], "-", "y"], "c"),  # expanded, so cancellations count
    ],
)
def test_hint_form(t, form):
    assert hint_form(t) == form


def test_substitute_does_not_mutate():
    e = [["x", "*", "y"], "+", ["-", "x"]]
    assert substitute(e, {"x": 3}) == [[3, "*", "y"], "+", ["-", 3]]
    assert e == [["x", "*", "y"], "+", ["-", "x"]]


def test_beq_against_x0_needs_the_x0_fact():
    # 2099556 solver pass: a beq against x0. Its rs2 receive is active once
    # the program pins the opcode, and reads x0, so its limbs are 0 (trusted:
    # x0 is never written). Before's comparison then reads as After's.
    (cmp,) = check("keccak", "2099556", "002", "003", ("completeness",))
    assert cmp.verified
    (off,) = check("keccak", "2099556", "002", "003", ("completeness",), trust_x0=False)
    assert off.counts("constraint")["undecided"] == 5
