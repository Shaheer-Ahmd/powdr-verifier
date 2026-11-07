"""Independent finite oracles for memory alias coverage and forced matching."""

import itertools
import random
from types import SimpleNamespace

from src.membus.facts import Gap, RecvUpper, Src
from src.polysolver import VarTable, poly
from src.polysolver.bounds import BoundPolySolver
from src.redesign.memory_alias import (
    AddressDescriptor,
    alias_partitions,
    pointer_descriptor,
    symbolic_space_plan,
)
from src.redesign.memory_interface import _checked_gap, _checked_upper


def _partition(values):
    groups = {}
    for i, value in enumerate(values):
        groups.setdefault(value, []).append(i)
    return tuple(sorted((tuple(g) for g in groups.values()), key=lambda g: g[0]))


def _evaluate(expr, environment):
    return poly.expand(expr, lambda name: poly.const(environment[name], 257), 257).get(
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
