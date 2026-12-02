"""Soundness of the LessThan rewrite (rule_based, 008 -> 009) with powdr's recipes as witnesses.

rule_based replaces OpenVM's LessThan gadget (b < (1, 0, 0, 0), i.e. b = 0)
with an is-zero pair. 009 still has the gadget's residue (marker booleanity
and the range-check send), so the markers and diff_val are shared columns,
and After's copies no longer follow Before's gadget. powdr lists them with
is_new = false recipes, so soundness overrides their same-name mapping:
Before's copies are renamed and mapped to the recipes, IfEqZero trees read by
PolySolver's rule I (mapping.override_same_name).

The later tests simulate the residue removed, in memory (the dump files are
never touched): the columns are then Before-only and reach the same recipes
through mapping source 7. The last ones check which columns are overridden,
on small circuits.
"""

import copy
import dataclasses
import re

import pytest

from src.polysolver import variables
from src.redesign.check import check_step
from src.redesign.mapping import BEFORE_COPY
from src.redesign.circuit import (
    Circuit,
    load_entry_pc,
    load_program,
    load_step,
    load_substitutions,
)

# The comparators rule_based rewrote: in 009 their columns appear only in
# booleanity constraints and the range-check send. 2106368's comparator 8
# keeps its whole gadget in 009 and must stay.
REWRITTEN = {"2104736": {"1", "2"}, "2106368": {"2"}}
GADGET = re.compile(r"^(?:diff_marker__\d_(\d+)|diff_val_(\d+))@")


def comparator(col: str) -> str | None:
    m = GADGET.match(col)
    return (m.group(1) or m.group(2)) if m else None


def cleaned(after: Circuit, rewritten: set[str]) -> Circuit:
    """009 without the rewritten comparators' residue; derived_columns kept."""

    def residue(e) -> bool:
        return any(comparator(v) in rewritten for v in variables(e))

    cons = [c for c in after.constraints if not residue(c)]
    buses = [
        bi for bi in after.bus_interactions
        if not any(residue(e) for e in [bi["mult"], *bi["args"]])
    ]
    cols = set()
    for e in cons:
        cols |= variables(e)
    for bi in buses:
        for e in [bi["mult"], *bi["args"]]:
            cols |= variables(e)
    return dataclasses.replace(
        after, constraints=cons, bus_interactions=buses, columns=frozenset(cols)
    )


@pytest.fixture(scope="module", params=sorted(REWRITTEN))
def step(request):
    block = request.param
    return dict(
        block=block,
        before=load_step("keccak", block, "008"),
        after=load_step("keccak", block, "009"),
        subs=load_substitutions("keccak", block),
        program=load_program("keccak", block),
        entry_pc=load_entry_pc("keccak", block),
    )


def soundness(step, after, **kw):
    return check_step(
        step["before"], after, step["subs"], ("soundness",),
        program=step["program"], entry_pc=step["entry_pc"], **kw,
    )[0]


def gadget_columns(step) -> list[str]:
    rewritten = REWRITTEN[step["block"]]
    return sorted(c for c in step["before"].columns if comparator(c) in rewritten)


def overridden(r) -> list[str]:
    return sorted(
        c.removesuffix(BEFORE_COPY)
        for c, s in r.mapping.source.items()
        if s == "recipe override"
    )


def test_the_override_takes_exactly_the_rewritten_comparators(step):
    # 2106368's comparator 8 keeps its gadget in 009 and keeps its names.
    r = soundness(step, step["after"])
    assert overridden(r) == gadget_columns(step)


def test_the_override_verifies_the_step_as_powdr_left_it(step):
    r = soundness(step, step["after"])
    assert r.verified
    rungs = {o.rung for o in r.obligations if o.via_mapping}
    assert "cond-split" in rungs and "table-semantics" in rungs


def test_under_the_same_name_mapping_the_gadget_is_undecided(step):
    r = soundness(step, step["after"], use_recipe_witness=False)
    assert overridden(r) == []
    assert any(o.rung == "undecided" for o in r.obligations)


def test_a_wrong_override_is_caught(step):
    # Flip one marker's recipe: m3 := 1 where b3 = 0, else 0.
    after = dataclasses.replace(
        step["after"], existing_recipes=copy.deepcopy(step["after"].existing_recipes)
    )
    m3 = next(c for c in gadget_columns(step) if c.startswith("diff_marker__3_"))
    (recipe,) = after.existing_recipes[m3]
    guard = recipe["IfEqZero"][0]
    after.existing_recipes[m3] = [{"IfEqZero": [guard, {"Constant": 1}, {"Constant": 0}]}]
    r = soundness(step, after)
    assert r.mapping.source.get(m3 + BEFORE_COPY) == "recipe override"
    undecided = [o for o in r.obligations if o.rung == "undecided"]
    assert undecided
    assert {o.reason for o in undecided} == {"cond case not proved"}


def test_recipes_verify_the_step_after_cleanup(step):
    after = cleaned(step["after"], REWRITTEN[step["block"]])
    r = soundness(step, after)
    cols = gadget_columns(step)
    assert len(cols) == 5 * len(REWRITTEN[step["block"]])  # 4 markers and diff_val each
    assert all(r.mapping.source.get(c) == "recipe" for c in cols)
    undecided = [o for o in r.obligations if o.rung == "undecided"]
    assert undecided == []
    rungs = {o.rung for o in r.obligations if o.via_mapping}
    assert "cond-split" in rungs and "table-semantics" in rungs


def test_without_recipes_the_columns_stay_unmapped(step):
    after = cleaned(step["after"], REWRITTEN[step["block"]])
    r = soundness(step, after, use_recipe_witness=False)
    assert set(gadget_columns(step)) <= r.mapping.unmapped


def test_a_wrong_recipe_is_caught(step):
    # Flip one marker's hint: m3 := 1 where b3 = 0, else 0.
    after = cleaned(step["after"], REWRITTEN[step["block"]])
    after = dataclasses.replace(after, derived=copy.deepcopy(after.derived))
    m3 = next(c for c in gadget_columns(step) if c.startswith("diff_marker__3_"))
    (recipe,) = after.derived[m3]
    guard = recipe["IfEqZero"][0]
    after.derived[m3] = [{"IfEqZero": [guard, {"Constant": 1}, {"Constant": 0}]}]
    r = soundness(step, after)
    assert r.mapping.source.get(m3) == "recipe"
    undecided = [o for o in r.obligations if o.rung == "undecided"]
    assert undecided
    assert {o.reason for o in undecided} == {"cond case not proved"}


# ------------------------------------------------- which columns are overridden

TIE = ["d@1", "-", "b@2"]  # Before: d = b
BOOL_D = ["d@1", "*", ["d@1", "-", 1]]
BOOL_B = ["b@2", "*", ["b@2", "-", 1]]
RECIPE = {"QuotientOrZero": ["b@2", 1]}  # how powdr writes the expression b


def tiny(label, constraints, derived):
    machine = {"constraints": constraints, "bus_interactions": [], "derived_columns": derived}
    return Circuit.from_machine(label, machine)


def tiny_soundness(before_derived=(), after_derived=(), after_constraints=(BOOL_D, BOOL_B)):
    """Before ties d to b; After keeps d only boolean, so d = b does not follow."""
    before = tiny("before", [TIE, BOOL_B], list(before_derived))
    after = tiny("after", list(after_constraints), list(after_derived))
    (r,) = check_step(before, after, {}, ("soundness",))
    return r


def test_a_column_with_its_first_existing_recipe_is_overridden():
    r = tiny_soundness(after_derived=[[False, "d@1", RECIPE]])
    assert r.mapping.source == {"d@1" + BEFORE_COPY: "recipe override"}
    assert r.verified


def test_the_same_name_mapping_cannot_prove_it():
    assert not tiny_soundness().verified


@pytest.mark.parametrize(
    "before_derived, after_derived",
    [
        ([[False, "d@1", RECIPE]], [[False, "d@1", RECIPE]]),  # its is_new = false recipe came at an earlier step
        ([], [[True, "d@1", RECIPE]]),  # is_new = true: a new column's recipe
        ([], [[False, "d@1", {"Unknown": []}]]),  # a recipe PolySolver cannot read
    ],
)
def test_other_columns_keep_their_name(before_derived, after_derived):
    r = tiny_soundness(before_derived, after_derived)
    assert "recipe override" not in r.mapping.source.values()
    assert not r.verified


def test_a_column_after_no_longer_mentions_is_left_to_the_sources():
    # d is Before-only: the existing sources map it, not the override.
    r = tiny_soundness(after_derived=[[False, "d@1", RECIPE]], after_constraints=[BOOL_B])
    assert r.mapping.source.get("d@1") in {"witness", "recipe"}
    assert r.verified


def test_an_overriding_recipe_is_still_checked():
    r = tiny_soundness(after_derived=[[False, "d@1", {"Constant": 0}]])
    assert r.mapping.source == {"d@1" + BEFORE_COPY: "recipe override"}
    assert not r.verified
