"""The final APC's active-row convention, checked without SMT.

An introduced global is_valid selector is part of the APC interface: the
soundness simulation concerns active rows. Before assuming it is one, check
the three obligations that make an inactive row harmless. No instruction
selector or pre-existing column is treated as this interface selector.
"""

from __future__ import annotations

from dataclasses import dataclass

from src.polysolver import BABYBEAR, Implied, PolySolver, VarTable, poly

from .circuit import STATELESS_BUSES, Circuit
from .tables import is_row


@dataclass(frozen=True)
class Validity:
    column: str
    checks: tuple[tuple[str, bool], ...]

    @property
    def checked(self) -> bool:
        return all(ok for _, ok in self.checks)


def active_selector(before: Circuit, after: Circuit) -> Validity | None:
    """Check an introduced global selector, or return None if there isn't one."""
    cols = sorted(
        c for c in after.columns - before.columns if c.startswith("is_valid@")
    )
    if not cols:
        return None
    if len(cols) != 1:
        return Validity(", ".join(cols), (("unique global selector", False),))
    col = cols[0]
    solver = PolySolver(VarTable(), after.columns)
    for i, c in enumerate(after.constraints):
        solver.add_premise(c, f"{after.label}:c{i}")
    solver.propagate()
    boolean = isinstance(solver.implies([col, "*", [col, "-", 1]]), Implied)

    def at_zero(e):
        return poly.expand(e, lambda _: {}, BABYBEAR).get((), 0)

    zero = all(at_zero(c) == 0 for c in after.constraints)
    for bi in after.bus_interactions:
        if not at_zero(bi["mult"]):
            continue
        if (
            bi["id"] not in STATELESS_BUSES
            or is_row(bi["id"], [at_zero(a) for a in bi["args"]]) is not True
        ):
            zero = False
            break

    # This assumption is only for proving the inactive branch. The active
    # branch gets the other value only once all side checks have passed.
    solver.add_range(col, 0, 0, "inactive-selector")
    solver.propagate()
    inactive = all(
        isinstance(solver.implies(bi["mult"]), Implied) for bi in after.bus_interactions
    )
    return Validity(
        col,
        (
            ("boolean", boolean),
            ("zero assignment", zero),
            ("inactive traffic", inactive),
        ),
    )
