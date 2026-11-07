"""Tuple proposal indexes are untrusted; only checked equalities merge them."""

from itertools import product

import pytest

from experiments.no_smt.traffic_match import TupleItem, merge_equal_tuples
from src.polysolver import PolySolver, VarTable


def solver(premises=(), **kwargs):
    s = PolySolver(VarTable(), ["a", "b", "c", "x", "y", "z"], **kwargs)
    for i, p in enumerate(premises):
        s.add_premise(p, f"p{i}")
    return s


def item(s, *args, bus=1):
    return TupleItem(bus, args, tuple(s.normal_form(a) for a in args))


def test_direct_premise_merges_tuples_with_different_normal_forms():
    s = solver([["x", "-", ["y", "+", 3]]])
    a, b = item(s, 2, "x"), item(s, 2, ["y", "+", 3])
    assert a.normal != b.normal
    closure = merge_equal_tuples([a, b], s)
    assert closure.groups == ((0, 1),)
    assert closure.edges[0].proofs[0].premises == ("p0",)
    assert closure.comparisons == closure.proposals == 1


def test_edges_prove_transitive_closure_without_adding_premises():
    s = solver([["x", "-", "y"], ["y", "-", "z"]], linear_combinations=False)
    before = (len(s._premises), s.solved_count)
    closure = merge_equal_tuples([item(s, "x", 0), item(s, "y", 0), item(s, "z", 0)], s)
    assert closure.groups == ((0, 1, 2),)
    assert len(closure.edges) == 2
    assert {
        p for edge in closure.edges for proof in edge.proofs for p in proof.premises
    } == {"p0", "p1"}
    assert (len(s._premises), s.solved_count) == before


def test_wrong_proposal_index_cannot_certify_unequal_arguments():
    s = solver()
    # Deliberately false normal forms: both x and y are advertised as zero.
    fake = ((), ())
    items = [TupleItem(1, ("x", 0), fake), TupleItem(1, ("y", 0), fake)]
    closure = merge_equal_tuples(items, s)
    assert closure.groups == ((0,), (1,)) and not closure.edges


def test_bus_and_arity_are_part_of_the_proposal_key():
    s = solver([["x", "-", "y"]])
    closure = merge_equal_tuples(
        [item(s, "x", 0), item(s, "y", 0, bus=999), item(s, "y", 0, 0)], s
    )
    assert closure.groups == ((0,), (1,), (2,)) and closure.comparisons == 0


def test_candidate_definitions_are_checked_by_the_same_query_contract():
    s = solver([["x", "-", "y"]])
    defs = s.make_defs({"fresh": ["y", "+", 1]})
    args = ((["x", "+", 1], 0), ("fresh", 0))
    items = [TupleItem(1, a, tuple(s.normal_form(e, defs) for e in a)) for a in args]
    closure = merge_equal_tuples(items, s, defs)
    assert closure.groups == ((0, 1),)
    assert closure.edges[0].proofs[0].defs == ("fresh",)


def test_budget_exhaustion_never_uses_a_partly_checked_edge():
    s = solver([["x", "-", "y"], ["a", "-", "b"]])
    items = [item(s, "x", "a", 0), item(s, "y", "b", 0)]
    closure = merge_equal_tuples(items, s, max_comparisons=1)
    assert closure.capped and closure.groups == ((0,), (1,))
    assert closure.comparisons == 1 and not closure.edges
    assert merge_equal_tuples(items, s, max_comparisons=2).groups == ((0, 1),)


def test_wide_buckets_and_partner_caps_only_lose_matches():
    s = solver([["x", "-", "y"], ["y", "-", "z"]])
    items = [item(s, "x", 0), item(s, "y", 0), item(s, "z", 0)]
    closure = merge_equal_tuples(items, s, max_bucket=2)
    assert closure.capped and closure.groups == ((0,), (1,), (2,))
    closure = merge_equal_tuples(items, s, max_partners=0)
    assert closure.capped and closure.groups == ((0,), (1,), (2,))
    with pytest.raises(ValueError):
        merge_equal_tuples(items, s, max_comparisons=-1)


def test_small_field_every_certified_component_has_equal_concrete_tuples():
    s = solver([["x", "-", ["y", "+", 2]], ["y", "-", "z"]], p=7, max_terms=6)
    items = [
        item(s, "x", 0),
        item(s, ["y", "+", 2], 0),
        item(s, ["z", "+", 2], 0),
        item(s, "y", 0),
    ]
    closure = merge_equal_tuples(items, s)
    assert closure.groups == ((0, 1, 2), (3,))
    for x, y, z in product(range(7), repeat=3):
        if (x - y - 2) % 7 or (y - z) % 7:
            continue
        values = [(x, 0), ((y + 2) % 7, 0), ((z + 2) % 7, 0), (y, 0)]
        for group in closure.groups:
            assert all(values[i] == values[group[0]] for i in group)
