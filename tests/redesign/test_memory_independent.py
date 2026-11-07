"""Independent finite oracles for memory alias coverage and forced matching."""

import itertools
import random
from types import SimpleNamespace

import pytest

from src.membus.facts import Gap, RecvUpper, Src
from src.polysolver import VarTable, poly
from src.polysolver.bounds import BoundPolySolver
from src.redesign.adapter import reference_solver
from src.redesign.circuit import Circuit
from src.redesign.memory_alias import (
    AddressDescriptor,
    alias_partitions,
    pointer_descriptor,
    symbolic_space_plan,
)
from src.redesign.memory_interface import _checked_gap, _checked_upper, plan_memory
from src.redesign.reference_reads import compile_reference_reads


def _partition(values):
    groups = {}
    for i, value in enumerate(values):
        groups.setdefault(value, []).append(i)
    return tuple(sorted((tuple(g) for g in groups.values()), key=lambda g: g[0]))


def _evaluate(expr, environment, p=257):
    return poly.expand(expr, lambda name: poly.const(environment[name], p), p).get(
        (), 0
    )


def test_alias_cover_includes_independent_high_bits_and_mixed_moduli():
    rng = random.Random(744012)
    checked = 0
    for _ in range(600):
        bases = [(("a", 1),), (("a", -1), ("b", 2))]
        descriptors = [
            AddressDescriptor(
                rng.choice(bases), rng.randrange(16), rng.choice((4, 8, 16)), ()
            )
            for _ in range(rng.randint(2, 6))
        ]
        result = alias_partitions(descriptors)
        if result is None:
            continue
        worlds, _ = result
        checked += 1
        for _ in range(50):
            environment = {"a": rng.randrange(32), "b": rng.randrange(32)}
            # Equal low residues can disagree in their full high-address bits.
            values = [
                (sum(environment[n] * c for n, c in d.base) + d.offset) % d.modulus
                + d.modulus * rng.randrange(4)
                for d in descriptors
            ]
            assert _partition(values) in worlds
    assert checked > 200


def test_prefix_unique_cutoffs_imply_unique_boundary_matching():
    # Independent of both production matching algorithms: enumerate the
    # complete assignments including exactly one initial and final boundary.
    for count in range(1, 5):
        rights = tuple(range(count + 1))  # 0=initial, 1..count=real sends
        assignments = tuple(itertools.permutations(rights))
        for cutoffs in itertools.product(range(count + 1), repeat=count):
            models = [
                choice
                for choice in assignments
                if choice[-1] != 0
                and all(
                    send == 0 or send <= cutoff
                    for send, cutoff in zip(choice[:-1], cutoffs, strict=True)
                )
            ]
            # The fast path is sufficient, deliberately conservative. A late
            # receive can also be forced to INITIAL by the final boundary.
            if sorted(cutoffs) == list(range(count)):
                assert len(models) == 1


def _pointer_fixture(offset=4, delta=1):
    k = [["low", "-", ["a", "+", "b"]], "-", offset]
    factor = [16, "*", k]
    constraint = [factor, "*", [factor, "-", delta]]
    solver = BoundPolySolver(
        VarTable(), ["low", "a", "b", "high"], p=257, max_terms=128
    )
    solver.add_premise(constraint, "actual-source")
    for name, upper in (("low", 15), ("a", 7), ("b", 7), ("high", 3)):
        solver.add_range(name, 0, upper, name + "-range")
    fact = SimpleNamespace(
        weights=(("a", 1), ("b", 1)), offset=offset, sources=(Src("constraint", 0),)
    )
    analysis = SimpleNamespace(
        machine={"constraints": [constraint]},
        affine=lambda column: fact if column == "low" else None,
    )
    return solver, analysis, ["low", "+", [16, "*", "high"]], constraint, fact


def test_pointer_congruence_certificate_holds_in_every_small_field_model():
    models = certificates = 0
    for offset, delta in itertools.product((-4, 0, 4), (1, 2, 16, 32)):
        solver, analysis, pointer, source, _ = _pointer_fixture(offset, delta)
        certificate = pointer_descriptor(solver, analysis, pointer)
        if certificate is None:
            continue
        certificates += 1
        for low, a, b, high in itertools.product(
            range(16), range(8), range(8), range(4)
        ):
            environment = {"low": low, "a": a, "b": b, "high": high}
            if _evaluate(source, environment) != 0:
                continue
            models += 1
            claimed = (
                sum(environment[n] * c for n, c in certificate.base)
                + certificate.offset
            )
            assert (
                _evaluate(pointer, environment) - claimed
            ) % certificate.modulus == 0
    assert certificates >= 3 and models >= 500


def test_untrusted_self_and_duplicate_base_weights_are_rejected():
    for weights in ((("low", -1), ("a", 1), ("b", 1)), (("a", 1), ("a", 2), ("b", 1))):
        solver, analysis, pointer, _, fact = _pointer_fixture()
        bad = SimpleNamespace(weights=weights, offset=fact.offset, sources=fact.sources)
        analysis.affine = lambda col, bad=bad: bad if col == "low" else None
        assert pointer_descriptor(solver, analysis, pointer) is None


def test_an_unchecked_ungating_proposal_cannot_grant_a_recv_upper():
    solver = BoundPolySolver(VarTable(), ["sel", "t", "pv", "lo"], p=257, max_terms=128)
    body = [["t", "-", "pv"], "-", "lo"]
    source = ["sel", "*", body]
    solver.add_premise(source, "actual-source")
    solver.add_range("sel", 0, 1, "selector-range")
    for name in ("t", "pv", "lo"):
        solver.add_range(name, 0, 10, name + "-range")
    analysis = SimpleNamespace(
        machine={"constraints": [source]},
        # Deliberately hostile extractor: pretend the unknown selector is 1.
        _ungate_lessthan=lambda _: (body, ()),
    )
    upper = RecvUpper("pv", "t", 0, sources=(Src("constraint", 0),))
    assert _checked_upper(solver, analysis, upper) is None
    solver.add_premise(["sel", "-", 1], "checked-selector")
    assert _checked_upper(solver, analysis, upper) is not None


def test_field_equalities_with_nonzero_integer_p_lifts_are_rejected():
    solver = BoundPolySolver(
        VarTable(), ["later", "earlier", "limb"], p=17, max_terms=16
    )
    # Both source equalities hold in F17, but their integer lifts are -17.
    # They imply neither later=earlier+1 nor earlier<=later over integers.
    solver.add_range("later", 0, 0, "later-range")
    solver.add_range("earlier", 16, 16, "earlier-range")
    solver.add_range("limb", 1, 1, "limb-range")
    gap = Gap("later", "earlier", 1)
    gap_source = ["later", "-", ["earlier", "+", 1]]
    recv_source = [["later", "-", "earlier"], "-", "limb"]
    solver.add_premise(gap_source, "modular-gap")
    solver.add_premise(recv_source, "modular-upper")
    analysis = SimpleNamespace(
        machine={"constraints": [recv_source]},
        _ungate_lessthan=lambda source: (source, ()),
    )
    upper = RecvUpper("earlier", "later", 0, sources=(Src("constraint", 0),))
    assert _checked_gap(solver, gap) is None
    assert _checked_upper(solver, analysis, upper) is None


def _symbolic_alias_fixture():
    names = ["a", "b", "low_a", "low_b", "high_a", "high_b"]
    names += [f"t{i}" for i in range(4)] + [f"pv{i}" for i in range(4)]
    solver = BoundPolySolver(VarTable(), names, p=257, max_terms=128)
    constraints, facts = [], {}
    for suffix in ("a", "b"):
        k = [f"low_{suffix}", "-", suffix]
        scaled = [16, "*", k]
        source = [scaled, "*", [scaled, "-", 1]]
        solver.add_premise(source, "pointer-" + suffix)
        constraints.append(source)
        facts[f"low_{suffix}"] = SimpleNamespace(
            weights=((suffix, 1),),
            offset=0,
            sources=(Src("constraint", len(constraints) - 1),),
        )
        for name, hi in ((suffix, 15), (f"low_{suffix}", 15), (f"high_{suffix}", 3)):
            solver.add_range(name, 0, hi, name + "-range")
    times = {f"t{i}": t for i, t in enumerate((1, 2, 4, 5))}
    uppers = {f"pv{i}": t for i, t in enumerate((0, 1, 3, 4))}
    for name, value in times.items():
        solver.add_range(name, value, value, "clock")
    for name, hi in uppers.items():
        solver.add_range(name, 0, hi, "recv-upper")
    rows, kinds = [], []
    for i, suffix in enumerate(("a", "b", "a", "b")):
        pointer = [f"low_{suffix}", "+", [16, "*", f"high_{suffix}"]]
        for kind, timestamp in ((256, f"pv{i}"), (1, f"t{i}")):
            rows.append(
                {"id": 1, "mult": kind, "args": [2, pointer, 0, 0, 0, 0, timestamp]}
            )
            kinds.append(kind)
    analysis = SimpleNamespace(machine={"constraints": constraints}, affine=facts.get)
    return solver, analysis, rows, kinds, times, uppers


def test_unknown_full_alias_must_not_use_separate_syntactic_boundaries():
    # Separate cells each force their own first send->second receive. If the
    # two pointers alias, the real chain interleaves and that edge is false.
    solver, analysis, rows, kinds, times, uppers = _symbolic_alias_fixture()
    pairs, _, issues = symbolic_space_plan(
        solver,
        analysis,
        rows,
        kinds,
        list(range(8)),
        {1, 4},
        times,
        {name: 0 for name in times},
        0,
        uppers,
        2,
        "reference",
    )
    assert not pairs
    assert any(issue.code == "symbolic-unforced-pair" for issue in issues)


def test_infeasible_alias_overapproximation_does_not_certify_by_vacuity():
    solver, analysis, rows, kinds, times, uppers = _symbolic_alias_fixture()
    # Every partition has too many sends, so there is no concrete memory
    # model. The API must return unsupported rather than imply every pair.
    kinds[0] = rows[0]["mult"] = 1
    times["pv0"] = 0
    pairs, proofs, issues = symbolic_space_plan(
        solver,
        analysis,
        rows,
        kinds,
        list(range(8)),
        {1, 4},
        times,
        dict.fromkeys(times, 0),
        0,
        uppers,
        2,
        "reference",
    )
    assert not pairs and not proofs
    assert any(issue.code == "symbolic-memory-infeasible" for issue in issues)


def _unknown_space_interleaving(space, inert):
    constraints = [
        ["t1", "-", ["t0", "+", 3]],
        [[["t0", "-", "p0"], "-", "lo0"], "-", 1],
        [[["t1", "-", "p1"], "-", "lo1"], "-", 1],
        [["t0", "-", "pb"], "-", "lob"],
    ]
    buses = []
    for mult, address_space, value, timestamp in (
        (-1, 1, "input", "p0"),
        (1, 1, "sent", "t0"),
        (-1, 1, "received", "p1"),
        (1, 1, "output", "t1"),
        (0 if inert else -1, space, "other_read", "pb"),
        (0 if inert else 1, space, "other_write", ["t0", "+", 1]),
    ):
        buses.append(
            {
                "id": 1,
                "mult": mult,
                "args": [address_space, 4, value, 0, 0, 0, timestamp],
            }
        )
    buses.extend(
        {"id": 3, "mult": 1, "args": [name, 4]} for name in ("lo0", "lo1", "lob")
    )
    return Circuit.from_machine(
        "source", {"constraints": constraints, "bus_interactions": buses}
    )


@pytest.mark.parametrize("kernel", [False, True])
@pytest.mark.parametrize(
    "space,inert,expected",
    [
        ("unknown_space", False, []),
        (2, False, [(1, 2)]),
        ("unknown_space", True, [(1, 2)]),
    ],
)
def test_partial_source_facts_cannot_ignore_an_active_unknown_address_space(
    kernel, space, inert, expected
):
    source = _unknown_space_interleaving(space, inert)
    solver = reference_solver(VarTable(), source, constants=True)
    if kernel:
        result = plan_memory(source, Circuit("empty", [], []), solver, certify_all=True)
        facts = result.interior_equalities(source, partial=True)
    else:
        result = compile_reference_reads(solver, source)
        facts = result.facts
    pairs = result.interior_pairs if kernel else result.pairs
    assert [(pair.send, pair.recv) for pair in pairs] == expected
    if not expected:
        assert result.issues and not facts
        # This is a real interleaving countermodel to the tempting AS1 pair:
        # the unknown space can be AS1, so the added access changes the value.
        environment = {
            "t0": 10,
            "t1": 13,
            "p0": 9,
            "p1": 11,
            "pb": 10,
            "lo0": 0,
            "lo1": 1,
            "lob": 0,
            "unknown_space": 1,
            "input": 0,
            "sent": 1,
            "other_read": 1,
            "other_write": 2,
            "received": 2,
            "output": 3,
        }
        for expression in source.constraints:
            assert _evaluate(expression, environment, solver.p) == 0
        assert 10 <= environment["pb"] < 11 <= environment["p1"] < 13
        tuples = [
            tuple(_evaluate(arg, environment, solver.p) for arg in row["args"])
            for row in source.bus_interactions[:6]
        ]
        assert tuples[1] == tuples[4]  # known-AS send -> unknown-AS receive
        assert tuples[5] == tuples[2]  # unknown-AS send -> known-AS receive
        assert tuples[1] != tuples[2]  # the ignored-interleaving claim is false
