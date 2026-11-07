"""Prove symbolic byte/range lookups from reference facts and XOR identities.

The polynomial solver knows no tables. This client supplies the table
semantics, checks every proposed equality through implies_equal, and names
the reference lookup behind any transferred range. Conditional range facts
are used only when the candidate's nonzero multiplicity forces their gate
nonzero, proved by candidate_mult = reference_mult * k.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from functools import reduce

from src.polysolver import NO_DEFS, Defs, Implied, poly, product_factors

from .circuit import Circuit
from .table_context import RESERVED_BUSES, valid_tuple_sizes
from .tables import BITWISE_LOOKUP, MAX_BITS, VARIABLE_RANGE_CHECKER


@dataclass(frozen=True)
class LookupProof:
    rung: str
    support: tuple[str, ...]

    @property
    def detail(self):
        return ", ".join(self.support)


@dataclass(frozen=True)
class _RangeFact:
    value: object
    upper: int
    mult: object
    tag: str
    support: tuple[str, ...]


def _support(verdict: Implied) -> set[str]:
    return {
        *verdict.premises,
        *(f"range {name}" for name in verdict.ranges),
        *(f"solved {tag}" for tag in verdict.solved),
    }


class LookupRows:
    """A reference-range index; every hit remains a proposal until checked."""

    def __init__(self, solver, reference: Circuit, tuple_tables=None):
        self.solver = solver
        # The caller supplies only an agreed reference/candidate environment.
        # Merely seeing a tuple lookup never selects any default bounds.
        self.tuple_tables = {
            bus: sizes
            for bus, raw in (tuple_tables or {}).items()
            if type(bus) is int
            and bus >= 0
            and bus not in RESERVED_BUSES
            and (sizes := valid_tuple_sizes(raw)) is not None
        }
        self.facts = defaultdict(list)
        self.activity_cache = {}
        self.near_facts = []
        self.near_index = defaultdict(list)
        for i, bi in enumerate(reference.stateless):
            args = bi["args"]
            forms = []
            if bi["id"] in self.tuple_tables:
                sizes = self.tuple_tables[bi["id"]]
                if len(args) == len(sizes):
                    source = self._tuple_source(bi["id"], sizes)
                    forms = [
                        (arg, size - 1, {source}) for arg, size in zip(args, sizes)
                    ]
            elif bi["id"] == VARIABLE_RANGE_CHECKER and len(args) == 2:
                bits = self._value(args[1])
                if bits is not None and bits[0] <= MAX_BITS:
                    forms = [(args[0], 2 ** bits[0] - 1, bits[1])]
            elif bi["id"] == BITWISE_LOOKUP and len(args) == 4:
                op = self._value(args[3])
                if op is not None and op[0] in (0, 1):
                    forms = [(args[0], 255, op[1]), (args[1], 255, op[1])]
                    forms.append((args[2], 0 if op[0] == 0 else 255, op[1]))
            for value, upper, used in forms:
                key = solver.normal_form(value)
                if key is not None:
                    self.facts[key].append(
                        _RangeFact(
                            value,
                            upper,
                            bi["mult"],
                            f"{reference.label}:b{i}",
                            tuple(sorted(used)),
                        )
                    )
        for key, facts in self.facts.items():
            for fact in facts:
                index = len(self.near_facts)
                self.near_facts.append(fact)
                for variable in poly.key_vars(key):
                    self.near_index[variable].append(index)

    def _value(self, e, defs=NO_DEFS):
        nf = self.solver.normal_form(e, defs)
        if nf == ():
            value = 0
        elif nf is not None and len(nf) == 1 and nf[0][0] == ():
            value = nf[0][1]
        else:
            return None
        proof = self.solver.implies_equal(e, value, defs)
        return (value, _support(proof)) if isinstance(proof, Implied) else None

    def _activity(self, candidate, reference, defs):
        """Support of cand != 0 => ref != 0, or None if not proved."""
        s = self.solver
        cnf, rnf = s.normal_form(candidate, defs), s.normal_form(reference)
        cache_key = cnf, rnf
        if cache_key in self.activity_cache:
            return self.activity_cache[cache_key]
        constant = self._value(reference)
        if constant is not None and constant[0] != 0:
            return constant[1]
        inactive = s.implies_equal(candidate, 0, defs)
        if isinstance(inactive, Implied):
            return _support(inactive)
        same = s.implies_equal(candidate, reference, defs)
        if isinstance(same, Implied):
            result = _support(same)
            self.activity_cache[cache_key] = result
            return result
        result = None
        if rnf:
            rd = dict(rnf)
            factors = list(product_factors(candidate))
            for index, factor in enumerate(factors):
                fnf = s.normal_form(factor, defs)
                if not fnf or set(dict(fnf)) != set(rd):
                    continue
                fd = dict(fnf)
                first = next(iter(rd))
                scale = fd[first] * pow(rd[first], -1, s.p) % s.p
                if any(fd[m] != c * scale % s.p for m, c in rd.items()):
                    continue
                rest = [scale, *(f for j, f in enumerate(factors) if j != index)]
                multiplier = reduce(lambda a, b: [a, "*", b], rest)
                proof = s.implies_equal(candidate, [reference, "*", multiplier], defs)
                if isinstance(proof, Implied):
                    result = _support(proof)
                    break
        self.activity_cache[cache_key] = result
        return result

    def _bounded(self, e, upper, mult, defs):
        interval = getattr(self.solver, "interval", None)
        bound = interval(e, defs) if interval is not None else None
        if bound is not None and bound.lo >= 0 and bound.hi <= upper:
            return set(bound.support)
        nf = self.solver.normal_form(e, defs)
        candidates = list(self.facts.get(nf, ()))
        # A proved equality need not normalize identically: for example,
        # bounded carry decompositions can have unique equal limbs. Normal
        # forms only propose a few nearby reference bounds; every transfer
        # still requires the actual expression equality and gate proof.
        scores = defaultdict(int)
        if nf is not None:
            for variable in poly.key_vars(nf):
                bucket = self.near_index.get(variable, ())
                if len(bucket) <= 64:
                    for index in bucket:
                        scores[index] += 1
        for index in sorted(scores, key=lambda i: (-scores[i], i))[:8]:
            fact = self.near_facts[index]
            if all(fact is not existing for existing in candidates):
                candidates.append(fact)
        for fact in candidates:
            if fact.upper > upper:
                continue
            equality = self.solver.implies_equal(e, fact.value, defs)
            if not isinstance(equality, Implied):
                continue
            active = self._activity(mult, fact.mult, defs)
            if active is not None:
                return {fact.tag, *fact.support, *_support(equality), *active}
        boolean_interval = getattr(self.solver, "boolean_interval", None)
        if upper >= 1 and boolean_interval is not None:
            boolean = boolean_interval(e, defs)
            if boolean is not None:
                return set(boolean.support)
        return None

    def _zero(self, e, mult, defs):
        proof = self.solver.implies_equal(e, 0, defs)
        return (
            _support(proof)
            if isinstance(proof, Implied)
            else self._bounded(e, 0, mult, defs)
        )

    def prove(self, bi: dict, defs: Defs = NO_DEFS) -> LookupProof | None:
        """Prove this candidate lookup from indexed reference facts/intervals."""
        args, mult = bi["args"], bi["mult"]
        if bi["id"] in self.tuple_tables:
            sizes = self.tuple_tables[bi["id"]]
            if len(args) != len(sizes):
                return None
            used = {self._tuple_source(bi["id"], sizes)}
            for arg, size in zip(args, sizes):
                bound = self._bounded(arg, size - 1, mult, defs)
                if bound is None:
                    return None
                used.update(bound)
            return LookupProof("configured-tuple", tuple(sorted(used)))
        if bi["id"] == VARIABLE_RANGE_CHECKER and len(args) == 2:
            bits = self._value(args[1], defs)
            if bits is None or bits[0] > MAX_BITS:
                return None
            used = self._bounded(args[0], 2 ** bits[0] - 1, mult, defs)
            return (
                None
                if used is None
                else LookupProof("lookup-range", tuple(sorted(used | bits[1])))
            )
        if bi["id"] != BITWISE_LOOKUP or len(args) != 4:
            return None
        opcode = self._value(args[3], defs)
        if opcode is None or opcode[0] not in (0, 1):
            return None
        x, y, z, _ = args
        bx, by = self._bounded(x, 255, mult, defs), self._bounded(y, 255, mult, defs)
        if bx is None or by is None:
            return None
        used = bx | by | opcode[1]
        if opcode[0] == 0:
            zero = self._zero(z, mult, defs)
            return (
                None
                if zero is None
                else LookupProof("lookup-range", tuple(sorted(used | zero)))
            )
        for constant, other in ((x, y), (y, x)):
            value = self._value(constant, defs)
            if value is None or value[0] not in (0, 255):
                continue
            rhs = other if value[0] == 0 else [255, "-", other]
            equal = self.solver.implies_equal(z, rhs, defs)
            if isinstance(equal, Implied):
                return LookupProof(
                    "lookup-identity", tuple(sorted(used | value[1] | _support(equal)))
                )
        equal = self.solver.implies_equal(x, y, defs)
        if isinstance(equal, Implied):
            zero = self._zero(z, mult, defs)
            if zero is not None:
                return LookupProof(
                    "lookup-identity", tuple(sorted(used | zero | _support(equal)))
                )
        bits_x = self._bounded(x, 1, mult, defs)
        if bits_x is not None:
            bits_y = self._bounded(y, 1, mult, defs)
            if bits_y is not None:
                rhs = [[x, "+", y], "-", [[2, "*", x], "*", y]]
                equal = self.solver.implies_equal(z, rhs, defs)
                if isinstance(equal, Implied):
                    return LookupProof(
                        "lookup-identity",
                        tuple(sorted(used | bits_x | bits_y | _support(equal))),
                    )
        return None

    @staticmethod
    def _tuple_source(bus, sizes):
        return f"configured tuple table {bus} sizes {list(sizes)}"
