"""Explicit tuple-table configuration from a dump's VM bus map.

There are no default table sizes. A per-step dump may omit its bus map and
inherit the base dump's environment; an explicitly present bus map always
replaces that environment, including malformed or empty configurations.
"""

from __future__ import annotations

from dataclasses import dataclass, field

RESERVED_BUSES = frozenset({0, 1, 2, 3, 6})


@dataclass(frozen=True)
class TupleTableContext:
    tables: dict[int, tuple[int, int]] = field(default_factory=dict)
    errors: tuple[str, ...] = ()


def valid_tuple_sizes(sizes) -> tuple[int, int] | None:
    """The supported OpenVM two-dimensional table sizes, or None.

    OpenVM's RangeTupleCheckerChip requires each size >1 and their product
    to be a power of two, with a checked u32 product in the bus constructor.
    These checks reject malformed environment data rather than guessing.
    """
    if not isinstance(sizes, (list, tuple)) or len(sizes) != 2:
        return None
    if any(type(size) is not int or size <= 1 for size in sizes):
        return None
    product = sizes[0] * sizes[1]
    if product > 0xFFFFFFFF or product & (product - 1):
        return None
    return tuple(sizes)


def tuple_table_context(
    dump: dict, inherited: TupleTableContext | None = None
) -> TupleTableContext:
    """Read explicit tuple descriptors, inheriting only an absent bus_map."""
    if "bus_map" not in dump:
        if inherited is None:
            return TupleTableContext()
        return TupleTableContext(dict(inherited.tables), inherited.errors)
    bus_map = dump["bus_map"]
    if not isinstance(bus_map, dict):
        return TupleTableContext(errors=("bus_map must be an object",))
    bus_ids = bus_map.get("bus_ids")
    if not isinstance(bus_ids, dict):
        return TupleTableContext(errors=("bus_map.bus_ids must be an object",))
    tables, errors, ids = {}, [], set()
    for raw_id, kind in bus_ids.items():
        try:
            if isinstance(raw_id, bool):
                raise TypeError
            bus = int(raw_id)
            if bus < 0 or str(bus) != str(raw_id) or bus in ids:
                raise ValueError
        except (TypeError, ValueError):
            errors.append(f"invalid or duplicate bus id {raw_id!r}")
            continue
        ids.add(bus)
        if not isinstance(kind, dict) or "Other" not in kind:
            continue
        other = kind["Other"]
        if not isinstance(other, dict) or "TupleRangeChecker" not in other:
            continue
        sizes = valid_tuple_sizes(other["TupleRangeChecker"])
        if (
            set(kind) != {"Other"}
            or set(other) != {"TupleRangeChecker"}
            or sizes is None
            or bus in RESERVED_BUSES
        ):
            errors.append(f"invalid tuple table descriptor for bus {bus}")
            continue
        tables[bus] = sizes
    return TupleTableContext(tables, tuple(errors))
