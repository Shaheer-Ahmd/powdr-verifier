"""Finite, alias-open forcing for two symbolic address bases.

This is a memory-interface client, not a polynomial solver rule. Pointer
gadgets yield checked necessary low-address congruences. With two bases,
only finitely many relative residues can make any two groups alias. For
each residue we include every subset of its possible collisions, because
equal low bits do not imply equal full addresses. That is an overapproximation
of all concrete alias partitions, rather than the unsound no-alias guess.

Within each partition an ordinary bipartite matching decides feasibility.
An edge is forced exactly when deleting it destroys every perfect matching.
No SMT library, solver subprocess, or assumed pointer nonaliasing is used.
"""

from __future__ import annotations

import itertools
import math
from collections import defaultdict
from dataclasses import dataclass

from src.membus.linform import linform, product
from src.polysolver import Implied

MAX_ALIAS_WORLDS = 4096
MAX_ALIAS_EDGES = 12
MAX_ALIAS_GROUPS = 256
MAX_MATCHING_ROWS = 128
MAX_EDGE_CHECKS = 100_000


@dataclass(frozen=True)
class AddressDescriptor:
    base: tuple[tuple[str, int], ...]
    offset: int
    modulus: int
    support: tuple[str, ...]


def _ceildiv(a, b):
    return -((-a) // b)


def pointer_descriptor(solver, analysis, pointer, label="reference"):
    """Check a necessary low-address congruence, or return None.

    The full pointer's signed integer lift must lie in [0,p). For a proposed
    low limb k=limb-base-offset, every product-factor root admitted by its
    independently checked integer window must be divisible by the address
    modulus. Analysis.affine is only a source/shape proposal.
    """
    from .memory_interface import _integer_window, _support

    lf = linform(pointer)
    if lf is None:
        return None
    if not lf.coeffs:
        return AddressDescriptor((), lf.const % solver.p, 0, ())
    full_window = _integer_window(solver, lf.coeffs, lf.const)
    if full_window is None or not 0 <= full_window[0] <= full_window[1] < solver.p:
        return None
    for column, coefficient in sorted(lf.coeffs, key=lambda x: (abs(x[1]), x[0])):
        if coefficient != 1:
            continue
        fact = analysis.affine(column)
        if fact is None:
            continue
        names = [name for name, _ in fact.weights]
        if column in names or len(set(names)) != len(names):
            continue
        other_coefficients = [abs(c) for name, c in lf.coeffs if name != column]
        modulus = math.gcd(*other_coefficients) if other_coefficients else 0
        if modulus <= 1:
            continue
        coefficients = {column: 1, **{name: -weight for name, weight in fact.weights}}
        constant = -fact.offset
        window = _integer_window(solver, tuple(coefficients.items()), constant)
        if window is None or not -solver.p < window[0] <= window[1] < solver.p:
            continue
        for source in fact.sources:
            if source.kind != "constraint":
                continue
            expression = analysis.machine["constraints"][source.index]
            source_proof = solver.implies(expression)
            if not isinstance(source_proof, Implied):
                continue
            shape = product(expression)
            if shape is None:
                continue
            roots = []
            valid = True
            for factor in (shape.left, shape.right):
                a = factor.coeff(column) % solver.p
                if not a or any(
                    (factor.coeff(name) - a * coefficients.get(name, 0)) % solver.p
                    for name in set(factor.columns) | coefficients.keys()
                ):
                    valid = False
                    break
                b = (factor.const - a * constant) % solver.p
                root = -b * pow(a, -1, solver.p) % solver.p
                roots += [
                    root + k * solver.p
                    for k in range(
                        _ceildiv(window[0] - root, solver.p),
                        (window[1] - root) // solver.p + 1,
                    )
                ]
            if not valid or not roots or any(root % modulus for root in roots):
                continue
            support = set(full_window[2]) | set(window[2])
            support.update(_support(source_proof))
            support.add(f"{label}:c{source.index}")
            base = tuple(
                sorted(
                    (name, weight % modulus)
                    for name, weight in fact.weights
                    if weight % modulus
                )
            )
            return AddressDescriptor(
                base,
                (fact.offset + lf.const) % modulus,
                modulus,
                tuple(sorted(support)),
            )
    return None


def alias_partitions(descriptors, max_worlds=MAX_ALIAS_WORLDS):
    """Cover all two-base alias partitions, or decline on resource/shape caps.

    Each input descriptor is one group of *proved equal full pointers*.
    Distinct offsets in the same normalized base are necessarily distinct.
    Same-base/same-offset groups with different full pointers would require
    another high-address partition and are deliberately unsupported here.
    """
    if len(descriptors) > MAX_ALIAS_GROUPS:
        return None
    moduli = [d.modulus for d in descriptors if d.modulus]
    modulus = math.gcd(*moduli) if moduli else 0
    if modulus <= 1:
        return None
    normalized = []
    for d in descriptors:
        base = tuple(
            (name, coefficient % modulus)
            for name, coefficient in d.base
            if coefficient % modulus
        )
        normalized.append((base, d.offset % modulus))
    if len(set(normalized)) != len(normalized):
        return None
    bases = sorted({base for base, _ in normalized})
    if len(bases) > 2:
        return None
    if len(bases) == 1:
        return [tuple((i,) for i in range(len(descriptors)))], modulus
    first = [i for i, (base, _) in enumerate(normalized) if base == bases[0]]
    second = [i for i, (base, _) in enumerate(normalized) if base == bases[1]]
    critical = defaultdict(list)
    for i in first:
        for j in second:
            critical[(normalized[i][1] - normalized[j][1]) % modulus].append((i, j))
    # The empty collision subset also covers every noncritical residue.
    worlds = {tuple((i,) for i in range(len(descriptors)))}
    for edges in critical.values():
        if len(edges) > MAX_ALIAS_EDGES:
            return None
        for selected in itertools.product((False, True), repeat=len(edges)):
            parents = list(range(len(descriptors)))

            def find(i, parents=parents):
                while parents[i] != i:
                    i = parents[i]
                return i

            for merge, (i, j) in zip(selected, edges, strict=True):
                if merge:
                    a, b = find(i), find(j)
                    parents[max(a, b)] = min(a, b)
            groups = defaultdict(list)
            for i in range(len(descriptors)):
                groups[find(i)].append(i)
            worlds.add(tuple(tuple(group) for _, group in sorted(groups.items())))
            if len(worlds) > max_worlds:
                return None
    return sorted(worlds), modulus


def perfect_cell_matching(sends, recvs, forbidden=None):
    """One complete cell matching, or None. Initial/final records are explicit.

    sends=(integer time,ordinal), recvs=(integer upper threshold,ordinal).
    Initial memory may supply any recv; exactly one input and one output
    per concrete cell are required. A removed edge is genuinely forbidden,
    so a second successful matching is a checked counterexample to forcing.
    """
    if len(sends) != len(recvs) or len({t for t, _ in sends}) != len(sends):
        return None
    graph = {
        recv: [-1, *(send for time, send in sends if time <= upper)]
        for upper, recv in recvs
    }
    graph[-1] = [send for _, send in sends]  # final recv; never consumes initial
    if forbidden is not None:
        recv, send = forbidden
        graph[recv] = [right for right in graph.get(recv, []) if right != send]
    owner = {}

    def visit(left, seen):
        for right in graph[left]:
            if right in seen:
                continue
            seen.add(right)
            if right not in owner or visit(owner[right], seen):
                owner[right] = left
                return True
        return False

    for left in sorted(graph, key=lambda row: (len(graph[row]), row)):
        if not visit(left, set()):
            return None
    return {left: right for right, left in owner.items()}


def symbolic_space_plan(
    solver,
    analysis,
    rows,
    kinds,
    ordinals,
    removed,
    times,
    components,
    component,
    uppers,
    space,
    label,
    *,
    certify_all=False,
):
    """Return universally forced pairs under every covered alias world.

    Removal mode requires every requested row to belong to a forced pair.
    Reference mode instead intersects forced interior edges across worlds,
    leaving unforced and boundary rows in the source interface.
    """
    from .memory_interface import (
        InteriorPair,
        MemoryIssue,
        MemoryProof,
        _support,
        _timestamp_slot,
    )

    if certify_all:
        removed = set(ordinals)
    groups = defaultdict(list)
    for ordinal in ordinals:
        lf = linform(rows[ordinal]["args"][1])
        if lf is None:
            return (
                [],
                [],
                [
                    MemoryIssue(
                        "symbolic-pointer-shape", "pointer is not affine", (ordinal,)
                    )
                ],
            )
        groups[lf].append(ordinal)
    grouped = [
        members for _, members in sorted(groups.items(), key=lambda item: str(item[0]))
    ]
    descriptors, used = [], set()
    for members in grouped:
        pointer = rows[members[0]]["args"][1]
        descriptor = pointer_descriptor(solver, analysis, pointer, label)
        if descriptor is None:
            return (
                [],
                [],
                [
                    MemoryIssue(
                        "symbolic-pointer-certificate",
                        "pointer low-address roots/window are not certified",
                        tuple(members),
                    )
                ],
            )
        for ordinal in members[1:]:
            proof = solver.implies_equal(pointer, rows[ordinal]["args"][1])
            if not isinstance(proof, Implied):
                return (
                    [],
                    [],
                    [
                        MemoryIssue(
                            "symbolic-group-equality",
                            "pointer grouping failed polynomial equality checking",
                            tuple(members),
                        )
                    ],
                )
            used.update(_support(proof))
        descriptors.append(descriptor)
        used.update(descriptor.support)
    cover = alias_partitions(descriptors)
    if cover is None:
        return (
            [],
            [],
            [
                MemoryIssue(
                    "alias-cover-limit",
                    "more than two bases, unresolved high address aliases, or alias cover budget",
                    tuple(ordinals),
                )
            ],
        )
    worlds, modulus = cover
    time_data = {}
    for ordinal in ordinals:
        slot = _timestamp_slot(rows[ordinal]["args"][-1])
        if slot is None:
            return (
                [],
                [],
                [
                    MemoryIssue(
                        "symbolic-time-proof",
                        "timestamp lacks a checked affine slot",
                        (ordinal,),
                    )
                ],
            )
        name, offset = slot
        bound = solver.interval(name)
        if bound is None or bound.lo + offset < 0 or bound.hi + offset >= solver.p:
            return (
                [],
                [],
                [
                    MemoryIssue(
                        "symbolic-time-window", "timestamp lift may wrap", (ordinal,)
                    )
                ],
            )
        used.update(bound.support)
        if kinds[ordinal] == 1:
            if name not in times or components[name] != component:
                return (
                    [],
                    [],
                    [
                        MemoryIssue(
                            "symbolic-time-proof",
                            "send clock lacks checked common base",
                            (ordinal,),
                        )
                    ],
                )
            time_data[ordinal] = times[name] + offset
        else:
            if name not in uppers:
                return (
                    [],
                    [],
                    [
                        MemoryIssue(
                            "symbolic-time-proof",
                            "recv upper bound is unproved",
                            (ordinal,),
                        )
                    ],
                )
            time_data[ordinal] = uppers[name] + offset
    cache = {}

    def cell_data(members):
        if members not in cache:
            sends = sorted((time_data[o], o) for o in members if kinds[o] == 1)
            recvs = sorted((time_data[o], o) for o in members if kinds[o] != 1)
            cache[members] = sends, recvs, perfect_cell_matching(sends, recvs)
        return cache[members]

    targets, feasible_worlds, checks = None, 0, 0
    for world in worlds:
        cells = [
            tuple(sorted(o for gi in group for o in grouped[gi])) for group in world
        ]
        if any(len(cell) > MAX_MATCHING_ROWS for cell in cells):
            return (
                [],
                [],
                [
                    MemoryIssue(
                        "alias-cell-limit",
                        "symbolic alias cell exceeds exact matching budget",
                    )
                ],
            )
        models = [cell_data(cell)[2] for cell in cells]
        if any(model is None for model in models):
            continue
        feasible_worlds += 1
        locations = {o: cell for cell in cells for o in cell}
        matching = {
            left: right
            for model in models
            for left, right in model.items()
            if left != -1
        }
        if targets is None:
            targets = {
                recv: matching[recv] for recv in removed if kinds[recv] == solver.p - 1
            }
            if certify_all:
                targets = {recv: send for recv, send in targets.items() if send != -1}
            if not certify_all and any(
                send == -1 or send not in removed for send in targets.values()
            ):
                return (
                    [],
                    [],
                    [
                        MemoryIssue(
                            "symbolic-removed-boundary",
                            "a feasible alias world makes a removed recv a boundary or kept consumer",
                        )
                    ],
                )
            if not certify_all and set(targets.values()) != {
                o for o in removed if kinds[o] == 1
            }:
                return (
                    [],
                    [],
                    [
                        MemoryIssue(
                            "symbolic-removed-output",
                            "removed sends are not exactly the removed recvs' sources",
                        )
                    ],
                )
        for recv, send in list(targets.items()):
            if matching[recv] != send:
                if certify_all:
                    targets.pop(recv)
                    continue
                return (
                    [],
                    [],
                    [
                        MemoryIssue(
                            "symbolic-unforced-pair",
                            f"recv {recv} has another source in an alias partition",
                            (send, recv),
                        )
                    ],
                )
            sends, recvs, _ = cell_data(locations[recv])
            checks += 1
            if checks > MAX_EDGE_CHECKS:
                return (
                    [],
                    [],
                    [
                        MemoryIssue(
                            "alias-forcing-limit",
                            "symbolic edge forcing exceeds deterministic budget",
                        )
                    ],
                )
            if perfect_cell_matching(sends, recvs, forbidden=(recv, send)) is not None:
                if certify_all:
                    targets.pop(recv)
                    continue
                return (
                    [],
                    [],
                    [
                        MemoryIssue(
                            "symbolic-unforced-pair",
                            f"recv {recv} can avoid proposed send {send}",
                            (send, recv),
                        )
                    ],
                )
    if not feasible_worlds or targets is None:
        return (
            [],
            [],
            [
                MemoryIssue(
                    "symbolic-memory-infeasible",
                    "no feasible matching in the alias overapproximation",
                )
            ],
        )
    pairs = [
        InteriorPair(send, recv, space, "alias-open")
        for recv, send in sorted(targets.items())
    ]
    proof = MemoryProof(
        "alias-open-forcing",
        f"{len(grouped)} groups; 2-base residue modulus {modulus}; "
        f"{len(worlds)} partitions, {feasible_worlds} feasible; {checks} edge-deletion checks",
        tuple(sorted(used)),
    )
    return pairs, [proof], []
