"""Soundness: a column only lookups use gets 0, or the root of a lookup argument."""
import pytest

from src.polysolver import PolySolver, VarTable
from src.redesign.check import check
from src.redesign.mapping import _lookup_only_value

M = 2013265920  # -1


def value(interactions, declared=("m",)):
    s = PolySolver(VarTable(), declared=declared)
    return _lookup_only_value("x", interactions, s, s.make_defs({}))


def test_bare_range_check_gets_zero():
    assert value([{"id": 3, "mult": 1, "args": ["x", 8]}]) == 0


def test_inlined_timestamp_limb_gets_the_root():
    # [x, 17] and [(4 - x)/2^17, 12]: 0 leaves the high limb huge; x = 4 zeroes it.
    looks = [
        {"id": 3, "mult": 1, "args": ["x", 17]},
        {"id": 3, "mult": 1, "args": [[[15360, "*", "x"], "-", 61440], 12]},
    ]
    assert value(looks) == 4


def test_bitwise_byte_check_gets_the_root():
    # remove_free's diff_val: "x - 1 is a byte" whenever a marker is on.
    looks = [{"id": 6, "mult": "m", "args": [["x", "+", M], 0, 0, 0]}]
    assert value(looks) == 1


def test_no_value_makes_every_lookup_a_row():
    looks = [
        {"id": 3, "mult": 1, "args": [["x", "+", 300], 8]},  # needs x in [-300, -45]
        {"id": 3, "mult": 1, "args": ["x", 8]},  # needs x < 256
    ]
    assert value(looks) is None


def test_stateful_use_is_left_unmapped():
    looks = [
        {"id": 3, "mult": 1, "args": ["x", 8]},
        {"id": 1, "mult": 1, "args": [1, 44, "x", 0, 0, 0, 0]},  # memory: Step C
    ]
    assert value(looks) is None


@pytest.mark.parametrize("block, frm, to", [("2099512", "035", "036")])
def test_timestamp_step_is_verified(block, frm, to):
    # remove_disconnected drops lower_decomp__0 with [x, 17] and [15360x - 61440, 12].
    (snd,) = check("keccak", block, frm, to, ("soundness",))
    col = "rd_aux_cols__base__timestamp_lt_aux__lower_decomp__0_3@122"
    assert snd.mapping.defs[col] == 4
    assert snd.mapping.source[col] == "lookup-only root"
    assert snd.verified
