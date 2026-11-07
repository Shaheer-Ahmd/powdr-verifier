"""Integer interval consequences of linear equations over a prime field.

This module knows only polynomials and ranges. A scaled linear equation can
be read over the integers when its interval is strictly inside (-p, p): its
only possible multiple of p is then zero. Bounds consistency, including
exactly-one groups, gives smaller intervals without searching assignments.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from functools import reduce

from .defs import NO_DEFS, Defs
from .expr import Expr
from .solver import Implied, PolySolver
from .table import Var


def _signed(c: int, p: int) -> int:
    c %= p
    return c if c <= p // 2 else c - p


def _ceildiv(a: int, b: int) -> int:
    return -((-a) // b)


@dataclass(frozen=True)
class IntervalBound:
    """A proved interval of integer field representatives, with its support."""

    lo: int
    hi: int
    support: tuple[str, ...] = ()


def linear_bounds(
    coefficients: Mapping[Var, int],
    constant: int,
    ranges: Mapping[Var, tuple[int, int]],
    p: int,
    groups: Iterable[frozenset[Var]] = (),
) -> dict[Var, tuple[int, int]]:
    """Narrowings entailed by one linear equation and the supplied ranges/groups.

    ``groups`` are trusted exactly-one sets, every member Boolean. A group
    can include variables absent from the equation (their weight is zero).
    Overlapping groups are safe: each written term is assigned to only one
    group, and ignoring correlations between those group terms only widens
    the computed interval. Unknown variables have the full field interval.

    A contradiction is deliberately unused and returns no narrowings.
    """
    if not coefficients:
        return {}
    groups = tuple(groups)
    owner = {}
    for gi, group in enumerate(groups):
        for v in sorted(group & coefficients.keys()):
            owner.setdefault(v, gi)
    grouped = sorted(set(owner.values()))
    singles = sorted(coefficients.keys() - owner.keys())
    scales = {1, p - 1, *(pow(c, -1, p) for c in coefficients.values() if c % p)}
    for scale in sorted(scales):
        a = {v: _signed(c * scale, p) for v, c in coefficients.items()}
        k = _signed(constant * scale, p)
        # Each term is either a single a_v*v or one exactly-one group's sum.
        terms: list[tuple[str, int, int, int, dict | None]] = []
        for v in singles:
            lo, hi = ranges.get(v, (0, p - 1))
            al, ah = a[v] * lo, a[v] * hi
            terms.append(("single", v, min(al, ah), max(al, ah), None))
        for gi in grouped:
            weights = {
                v: a[v] if owner.get(v) == gi else 0
                for v in sorted(groups[gi])
                if ranges.get(v, (0, p - 1))[0] <= 1 <= ranges.get(v, (0, p - 1))[1]
            }
            if not weights:
                return {}
            terms.append(
                ("group", gi, min(weights.values()), max(weights.values()), weights)
            )
        low = k + sum(t[2] for t in terms)
        high = k + sum(t[3] for t in terms)
        if not -p < low <= 0 <= high < p:
            continue
        narrowed = {}
        for kind, index, lo, hi, weights in terms:
            lower, upper = -(high - hi), -(low - lo)
            if kind == "single":
                v, av = index, a[index]
                if not av:
                    continue
                if av > 0:
                    vlo, vhi = _ceildiv(lower, av), upper // av
                else:
                    vlo, vhi = _ceildiv(upper, av), lower // av
                old = ranges.get(v, (0, p - 1))
                vlo, vhi = max(old[0], vlo), min(old[1], vhi)
                if vlo > vhi:
                    return {}
                if (vlo, vhi) != old:
                    narrowed[v] = (vlo, vhi)
            else:
                if not any(lower <= w <= upper for w in weights.values()):
                    return {}
                for v, w in weights.items():
                    if not lower <= w <= upper:
                        narrowed[v] = (0, 0)
        if narrowed:
            return narrowed
    return {}


class BoundPolySolver(PolySolver):
    """PolySolver plus generic interval propagation in its existing work list.

    An experimental subclass keeps this rule independent from the existing
    N/S/D/O/C policies. Rules write only through _narrow_domain; pins still
    enter Sol only through the usual collapse listener. Tightening any
    interval requeues its premises, because a later tightening can unlock a
    no-wrap interpretation. A per-work-list budget limits expensive reads.
    """

    BOUNDS_READ_CAP = 20_000
    BOUNDS_VARIABLE_CAP = 64

    def __init__(self, *args, **kwargs):
        self.bounds_reads = 0
        self.bounds_narrowings = 0
        self._bounds_remaining = self.BOUNDS_READ_CAP
        super().__init__(*args, **kwargs)

    def _run_queue(self) -> None:
        self._bounds_remaining = self.BOUNDS_READ_CAP
        super()._run_queue()

    def interval(self, e: Expr, defs: Defs = NO_DEFS) -> IntervalBound | None:
        """A proved interval for e's integer representative, or None.

        Monomials use the stored nonnegative variable intervals; signed
        coefficients preserve the polynomial modulo p. If the integer sum
        stays within one interval [k*p, (k+1)*p), reducing its endpoints is
        exact. Crossing that boundary is deliberately left unknown. A
        degree cap avoids enormous integer powers on unusual expressions.
        The normal form only proposes the expression: implies_equal also
        checks its equality and records the definitions/solved facts used.
        """
        key = self.normal_form(e, defs)
        if key is None or any(sum(power for _, power in m) > 8 for m, _ in key):
            return None
        low = high = 0
        read = set()
        terms = []
        for monomial, coefficient in key:
            if not monomial:
                low += coefficient
                high += coefficient
                terms.append(coefficient)
                continue
            lower = upper = 1
            factors = [coefficient]
            for v, exponent in monomial:
                read.add(v)
                domain = self._domains.get(v)
                lo, hi = (
                    (domain.lo, domain.hi) if domain is not None else (0, self.p - 1)
                )
                lower *= lo**exponent
                upper *= hi**exponent
                factors += [self.table.name(v)] * exponent
            signed = _signed(coefficient, self.p)
            low += min(signed * lower, signed * upper)
            high += max(signed * lower, signed * upper)
            terms.append(reduce(lambda a, b: [a, "*", b], factors))
        if low // self.p != high // self.p:
            return None
        written = reduce(lambda a, b: [a, "+", b], terms, 0)
        equal = self.implies_equal(e, written, defs)
        if not isinstance(equal, Implied):
            return None
        support = set(equal.premises)
        support.update(f"range {name}" for name in equal.ranges)
        support.update(f"solved {tag}" for tag in equal.solved)
        support.update(self._domain_tags(v for v in sorted(read) if v in self._domains))
        return IntervalBound(low % self.p, high % self.p, tuple(sorted(support)))

    def boolean_interval(self, e: Expr, defs: Defs = NO_DEFS) -> IntervalBound | None:
        """Prove e in {0,1} by checking e*(e-1)=0 over the field.

        Unlike per-variable domains, this also applies to an expression
        involving several variables. No table semantics are involved.
        """
        proof = self.implies([e, "*", [e, "-", 1]], defs)
        if not isinstance(proof, Implied):
            return None
        support = {
            *proof.premises,
            *(f"range {name}" for name in proof.ranges),
            *(f"solved {tag}" for tag in proof.solved),
        }
        return IntervalBound(0, 1, tuple(sorted(support)))

    def _narrow_domain(self, v, lo, hi, tags, values=None) -> bool:
        old = self._domains.get(v)
        already = set(old.tags) if old is not None else set()
        tags = list(dict.fromkeys(t for t in tags if t not in already))
        changed = super()._narrow_domain(v, lo, hi, tags, values)
        if changed:
            self._requeue_premises_of((v,))
        return changed

    def _propagate_premise(self, i: int) -> None:
        super()._propagate_premise(i)
        if not self._bounds_remaining:
            return
        vs = self._vars_now(i)
        if not vs or len(vs) > self.BOUNDS_VARIABLE_CAP:
            return
        # At least one range, and at most one unrestricted field value.
        known = sum(v in self._domains for v in vs)
        if not known or len(vs) - known > 1:
            return
        self._bounds_remaining -= 1
        self.bounds_reads += 1
        linear = self._linear(self._premise_key(i))
        if linear is None or not linear[0]:
            return
        a, c0 = linear
        group_ids = sorted({g for v in a for g in self._group_index.get(v, ())})
        groups, used_groups = [], []
        for g in group_ids:
            lin = self._linear(self._premise_key(g))
            if lin and lin[1] == self.p - 1 and self._is_group(*lin):
                groups.append(frozenset(lin[0]))
                used_groups.append(g)
        read_vars = set(a).union(*groups)
        ranges = {
            v: (self._domains[v].lo, self._domains[v].hi)
            for v in read_vars
            if v in self._domains
        }
        changes = linear_bounds(a, c0, ranges, self.p, groups)
        if not changes:
            return
        tags = self._premise_tags(i)
        tags += [t for g in used_groups for t in self._premise_tags(g)]
        tags += self._domain_tags(v for v in sorted(read_vars) if v in self._domains)
        for v, (lo, hi) in changes.items():
            self.bounds_narrowings += self._narrow_domain(v, lo, hi, tags)
