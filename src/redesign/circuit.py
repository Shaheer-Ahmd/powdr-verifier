"""One circuit dump, reduced to what the per-constraint sweep needs."""

from __future__ import annotations

from dataclasses import dataclass, field
from functools import lru_cache
from pathlib import Path
from typing import Any

from src.lens.loader import load, machine_of
from src.lens.resolve import group_dir, resolve, substitutions_path
from src.paths import POWDR_DUMPS_DIR
from src.polysolver import BABYBEAR, Expr, UnsupportedExpr, poly, variables

from .table_context import TupleTableContext, tuple_table_context

MEMORY_BUS = 1
# Lookups into fixed tables: PcLookup, VariableRangeChecker, BitwiseLookup,
# TupleRangeChecker. Ids as in src/bus_interactions/__init__.py::OpenVMBusInteraction
# (not imported: that module pulls in pysmt). Memory and the execution bridge
# are stateful and belong to Step C.
STATELESS_BUSES = frozenset({2, 3, 6, 7})


@dataclass
class Circuit:
    label: str  # e.g. "008_trivial_simp"
    constraints: list[Expr]
    bus_interactions: list[dict]
    derived: dict[str, list[dict]] = field(default_factory=dict)  # name -> recipes
    columns: frozenset[str] = frozenset()
    tuple_tables: dict[int, tuple[int, int]] = field(default_factory=dict)
    tuple_table_errors: tuple[str, ...] = ()

    @classmethod
    def from_machine(
        cls, label: str, machine: dict, tuple_context: TupleTableContext | None = None
    ) -> Circuit:
        derived: dict[str, list[dict]] = {}
        for entry in machine.get("derived_columns", []):
            name, recipe = entry[-2], entry[-1]  # [is_new?, name, recipe]
            derived.setdefault(name, []).append(recipe)
        cons = machine.get("constraints", [])
        buses = machine.get("bus_interactions", [])
        # Columns come from constraints and buses only. Derived recipes can
        # mention columns the circuit no longer has.
        cols: set[str] = set()
        for e in cons:
            cols |= variables(e)
        for bi in buses:
            for e in [bi["mult"], *bi["args"]]:
                cols |= variables(e)
        context = tuple_context or TupleTableContext()
        return cls(
            label,
            cons,
            buses,
            derived,
            frozenset(cols),
            dict(context.tables),
            context.errors,
        )

    @classmethod
    def from_dump(
        cls, label: str, dump: dict, base_context: TupleTableContext | None = None
    ) -> Circuit:
        context = tuple_table_context(dump, base_context)
        return cls.from_machine(label, machine_of(dump), context)

    @property
    def stateless(self) -> list[dict]:
        """Stateless bus interactions: each one is a fact "mult != 0 => args in table"."""
        return [
            bi
            for bi in self.bus_interactions
            if bi["id"] in STATELESS_BUSES or bi["id"] in self.tuple_tables
        ]


def load_step(group: str, block: str, step: str, root: Path | None = None) -> Circuit:
    """Load ``apc_candidate_<block>_<step>`` from the group's dump directory."""
    entry = resolve(group, block, step, root or POWDR_DUMPS_DIR)
    context = load_tuple_table_context(group, block, root)
    return Circuit.from_dump(entry.label, load(entry.path), context)


def load_tuple_table_context(
    group: str, block: str, root: Path | None = None
) -> TupleTableContext:
    """The base dump's explicit configuration, cached by file identity/version."""
    entry = resolve(group, block, "000", root or POWDR_DUMPS_DIR)
    stat = entry.path.stat()
    return _base_tuple_context(entry.path.resolve(), stat.st_mtime_ns, stat.st_size)


@lru_cache(maxsize=256)
def _base_tuple_context(path: Path, modified_ns: int, size: int) -> TupleTableContext:
    return tuple_table_context(load(path))


def load_substitutions(
    group: str, block: str, root: Path | None = None
) -> dict[str, Expr]:
    """The block's eliminated columns and what replaced them (empty if no file)."""
    path = substitutions_path(group_dir(group, root or POWDR_DUMPS_DIR), block)
    return {name: e for name, e in load(path)} if path else {}


def substitute(e: Expr, mapping: dict[str, Expr]) -> Expr:
    """``e`` with every mapped variable replaced; ``e`` itself is not modified."""
    if isinstance(e, str):
        return mapping.get(e, e)
    if isinstance(e, list):
        if len(e) == 2:
            return [e[0], substitute(e[1], mapping)]
        return [substitute(e[0], mapping), e[1], substitute(e[2], mapping)]
    return e


def substitute_interaction(bi: dict, mapping: dict[str, Expr]) -> dict:
    """A copy of a bus interaction with ``mapping`` applied to mult and args."""
    return {
        "id": bi["id"],
        "mult": substitute(bi["mult"], mapping),
        "args": [substitute(a, mapping) for a in bi["args"]],
    }


def interaction_columns(bi: dict) -> set[str]:
    """Columns of a bus interaction's mult and args."""
    return set().union(*(variables(e) for e in [bi["mult"], *bi["args"]]))


def byte_ranges(c: Circuit, p: int = BABYBEAR) -> list[tuple[str, int, int]]:
    """Data limbs of memory receives are bytes (the MEMORY_RECV_BYTES consequence).

    Only receives with constant multiplicity -1 and limbs that are bare
    columns count; a gated receive is skipped, which costs completeness only.
    """
    out: dict[str, tuple[str, int, int]] = {}
    for bi in c.bus_interactions:
        mult = bi["mult"]
        if bi["id"] != MEMORY_BUS:
            continue
        # Later passes often spell -1 as a unary expression instead of p-1.
        # Expand over the field, including cancellations such as g-g-1.
        try:
            value = poly.expand(mult, poly.var_poly, p)
        except (UnsupportedExpr, poly.ExpansionLimit):
            continue
        if value != {(): p - 1}:
            continue
        # args are [address_space, pointer, data..., timestamp]
        for limb in bi["args"][2:-1]:
            if isinstance(limb, str):
                out[limb] = (limb, 0, 255)
    return list(out.values())


def recipe_columns(recipe: Any) -> set[str]:
    """Column names anywhere inside a derived-column recipe."""
    if isinstance(recipe, str):
        return {recipe} if "@" in recipe else set()
    if isinstance(recipe, dict):
        recipe = list(recipe.values())
    if isinstance(recipe, list):
        return set().union(*(recipe_columns(r) for r in recipe)) if recipe else set()
    return set()
