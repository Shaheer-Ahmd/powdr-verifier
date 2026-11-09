"""Soundness: an opaque recipe is only a suggestion; the column gets a value of our own."""
import pytest

from src.polysolver import Quotient
from src.redesign.check import check


@pytest.mark.parametrize("block", ["2104736", "2106368"])
def test_dropped_markers_get_zero(block):
    # remove_disconnected drops the markers' booleanity m*(m - 1); their IfEqZero
    # recipe is opaque, so they fall to the witness search, then to 0.
    (snd,) = check("keccak", block, "016", "017", ("soundness",))
    markers = {c for c in snd.mapping.source if c.startswith("diff_marker")}
    assert markers
    assert {snd.mapping.source[c] for c in markers} == {"witness zero"}
    assert {snd.mapping.defs[c] for c in markers} == {0}
    assert snd.verified


@pytest.mark.parametrize("block", ["2104736", "2106368"])
def test_dropped_diff_val_gets_the_root(block):
    # remove_free drops diff_val and its byte check [diff_val - 1, 0, 0, 0] (bus 6);
    # 0 is not a row, the root 1 is.
    (snd,) = check("keccak", block, "015", "016", ("soundness",))
    vals = {c for c in snd.mapping.source if c.startswith("diff_val")}
    assert vals
    assert {snd.mapping.source[c] for c in vals} == {"lookup-only root"}
    assert {snd.mapping.defs[c] for c in vals} == {1}
    assert snd.verified


def test_recipes_stay_in_completeness():
    # In completeness the recipe is what After's prover runs, so it is kept.
    cmp, _ = check("keccak", "2105468", "008", "009")
    assert cmp.mapping.source["free_var_64@64"] == "derived"
    assert isinstance(cmp.mapping.defs["free_var_64@64"], Quotient)
