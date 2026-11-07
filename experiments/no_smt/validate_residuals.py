"""Isolated SMT diagnostics for exported no-SMT residuals.

This module is never imported by the verifier. It exports only reference
facts and separately substitutes candidate witness definitions in the goal.
UNSAT of the negated goal establishes implication by the selected reference
slice. SAT is only a model of that slice, never a whole-program counterexample.
Every actual solver check is explicitly counted and timed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import time
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

BABYBEAR = 2_013_265_921
ROOT = Path(__file__).resolve().parents[2]


class Unsupported(ValueError):
    """An input cannot be exported faithfully by this diagnostic tool."""


def names(expression):
    if type(expression) is int:
        return set()
    if isinstance(expression, str) and expression:
        return {expression}
    if isinstance(expression, list):
        if len(expression) == 2 and expression[0] == "-":
            return names(expression[1])
        if len(expression) == 3 and expression[1] in ("+", "-", "*"):
            return names(expression[0]) | names(expression[2])
    raise Unsupported(f"malformed polynomial expression: {expression!r}")


def is_prime(p):
    """Deterministic Miller-Rabin in the supported unsigned 64-bit domain."""
    if type(p) is not int or not 2 <= p < 2**64:
        return False
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if p % a == 0:
            return p == a
    odd, power = p - 1, 0
    while odd % 2 == 0:
        odd //= 2
        power += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % p == 0:
            continue
        x = pow(a, odd, p)
        if x in (1, p - 1):
            continue
        for _ in range(power - 1):
            x = x * x % p
            if x == p - 1:
                break
        else:
            return False
    return True


def number(value):
    return str(value) if value >= 0 else f"(- {-value})"


def conjunction(parts):
    return (
        "true"
        if not parts
        else parts[0]
        if len(parts) == 1
        else f"(and {' '.join(parts)})"
    )


def disjunction(parts):
    return (
        "false"
        if not parts
        else parts[0]
        if len(parts) == 1
        else f"(or {' '.join(parts)})"
    )


@dataclass(frozen=True)
class Fact:
    key: str
    kind: str
    payload: object
    variables: frozenset[str]
    tags: tuple[str, ...] = ()


def _row_names(row):
    if not isinstance(row, dict) or type(row.get("id")) is not int:
        raise Unsupported("malformed bus row")
    if not isinstance(row.get("args"), list) or "mult" not in row:
        raise Unsupported("malformed bus arguments/multiplicity")
    return set().union(*(names(e) for e in [row["mult"], *row["args"]]))


def source_facts(context, p):
    facts, reference_names, omitted_buses = [], set(), []
    for i, entry in enumerate(context.get("premises", [])):
        if (
            not isinstance(entry, list)
            or len(entry) != 2
            or not isinstance(entry[1], str)
        ):
            raise Unsupported("malformed reference premise/tag")
        expression, tag = entry
        used = names(expression)
        reference_names.update(used)
        facts.append(
            Fact(f"premise:{i}", "polynomial", expression, frozenset(used), (tag,))
        )
    for name, entry in sorted(context.get("solved", {}).items()):
        if not isinstance(name, str) or not isinstance(entry, list) or len(entry) != 2:
            raise Unsupported("malformed reference solved equation")
        expression, tags = entry
        if not isinstance(tags, list) or any(not isinstance(t, str) for t in tags):
            raise Unsupported("malformed solved-equation tags")
        used = names(expression) | {name}
        reference_names.update(used)
        facts.append(
            Fact(
                f"solved:{name}",
                "polynomial",
                [name, "-", expression],
                frozenset(used),
                tuple(tags),
            )
        )
    for name, domain in sorted(context.get("domains", {}).items()):
        if (
            not isinstance(name, str)
            or not isinstance(domain, list)
            or len(domain) != 4
        ):
            raise Unsupported("malformed reference domain")
        lo, hi, values, tags = domain
        if type(lo) is not int or type(hi) is not int or not 0 <= lo <= hi < p:
            raise Unsupported(
                "domain interval is not a canonical field-residue interval"
            )
        if values is not None and (
            not isinstance(values, list)
            or any(type(v) is not int or not lo <= v <= hi for v in values)
        ):
            raise Unsupported("malformed finite domain")
        if not isinstance(tags, list) or any(not isinstance(t, str) for t in tags):
            raise Unsupported("malformed domain tags")
        reference_names.add(name)
        facts.append(
            Fact(
                f"domain:{name}",
                "domain",
                (name, lo, hi, values),
                frozenset({name}),
                tuple(tags),
            )
        )
    for i, row in enumerate(context.get("reference_buses", [])):
        used = _row_names(row)
        reference_names.update(used)
        if row["id"] in (3, 6):
            facts.append(
                Fact(
                    f"lookup:{i}", "lookup", row, frozenset(used), (f"reference:b{i}",)
                )
            )
        else:
            # Stateful consequences already appear as named reference facts.
            # Program/tuple tables require explicit configurations not in this export.
            omitted_buses.append({"ordinal": i, "id": row["id"]})
    return facts, reference_names, omitted_buses


def source_cone(facts, seeds, max_rows=256, rounds=4):
    """A deterministic weaker source slice; no omitted premise is invented."""
    if not 1 <= max_rows <= 1024 or not 1 <= rounds <= 32:
        raise Unsupported("source-cone caps: rows must be 1..1024 and rounds 1..32")
    index = defaultdict(list)
    priority = {"domain": 0, "polynomial": 1, "lookup": 2}
    facts = sorted(facts, key=lambda f: (priority[f.kind], f.key))
    for i, fact in enumerate(facts):
        for variable in fact.variables:
            index[variable].append(i)
    selected, used, frontier = set(), set(seeds), set(seeds)
    candidates = {i for i, f in enumerate(facts) if not f.variables}
    hit_cap = False
    for _ in range(rounds):
        candidates.update(i for name in frontier for i in index[name])
        new_variables = set()
        for i in sorted(candidates - selected):
            if len(selected) == max_rows:
                hit_cap = True
                break
            selected.add(i)
            new_variables.update(facts[i].variables - used)
        used.update(new_variables)
        frontier = new_variables
        candidates.clear()
        if hit_cap or not frontier:
            break
    return (
        [facts[i] for i in sorted(selected)],
        used,
        {
            "selected_rows": len(selected),
            "available_rows": len(facts),
            "omitted_rows": len(facts) - len(selected),
            "hit_row_cap": hit_cap,
            "round_limit": rounds,
            "scope": "reference slice; SAT is not a whole-program counterexample",
        },
    )


class Encoder:
    def __init__(self, p, reference_names, definitions=None):
        self.p = p
        self.reference_names = set(reference_names)
        self.symbols = {name: f"v{i}" for i, name in enumerate(sorted(reference_names))}
        self.definitions = definitions or {}
        self.auxiliary = {}
        self.definition_constraints = []
        self.used_goal_names = set()

    def expression(self, expression, candidate=False):
        names(expression)  # Reject booleans, malformed operators and opaque values.
        if type(expression) is int:
            value = expression % self.p
            return number(value if value <= self.p // 2 else value - self.p)
        if isinstance(expression, str):
            if candidate and expression in self.definitions:
                return self.definition(expression)
            if expression not in self.reference_names:
                raise Unsupported(f"unmapped/non-reference variable {expression!r}")
            if candidate:
                self.used_goal_names.add(expression)
            return self.symbols[expression]
        if len(expression) == 2:
            return f"(- {self.expression(expression[1], candidate)})"
        a, op, b = expression
        return f"({op} {self.expression(a, candidate)} {self.expression(b, candidate)})"

    def definition(self, name):
        rhs = self.definitions[name]
        if isinstance(rhs, dict):
            if rhs.get("kind") != "Quotient" or set(rhs) != {"kind", "opaque"}:
                raise Unsupported(f"unsupported opaque definition for {name}")
            content = rhs["opaque"]
            if not isinstance(content, dict) or set(content) != {"QuotientOrZero"}:
                raise Unsupported(f"malformed total quotient for {name}")
            operands = content["QuotientOrZero"]
            if not isinstance(operands, list) or len(operands) != 2:
                raise Unsupported(f"malformed quotient operands for {name}")
            if name not in self.auxiliary:
                numerator, denominator = operands
                self.used_goal_names.update(names(numerator) | names(denominator))
                n = self.expression(numerator)
                d = self.field(denominator)
                auxiliary = f"q{len(self.auxiliary)}"
                self.auxiliary[name] = auxiliary
                self.definition_constraints.append(
                    f"(and (<= 0 {auxiliary}) (< {auxiliary} {self.p}) "
                    f"(ite (= {d} 0) (= {auxiliary} 0) "
                    f"(= (mod (- (* {auxiliary} {d}) {n}) {self.p}) 0)))"
                )
            return self.auxiliary[name]
        # Definitions are flat reference terms. They do not rewrite a source
        # variable of the same name, and cannot recursively consume each other.
        self.used_goal_names.update(names(rhs))
        return self.expression(rhs)

    def field(self, expression, candidate=False):
        return f"(mod {self.expression(expression, candidate)} {self.p})"

    def zero(self, expression, candidate=False):
        if type(expression) is int:
            return "true" if expression % self.p == 0 else "false"
        if (
            isinstance(expression, list)
            and len(expression) == 3
            and expression[1] == "*"
        ):
            # Exact only because p is independently checked prime.
            parts = [
                self.zero(expression[0], candidate),
                self.zero(expression[2], candidate),
            ]
            return (
                "true"
                if "true" in parts
                else disjunction([x for x in parts if x != "false"])
            )
        return f"(= {self.field(expression, candidate)} 0)"

    def lookup(self, row, candidate=False):
        _row_names(row)
        args = [self.field(e, candidate) for e in row["args"]]
        if row["id"] == 3 and len(args) == 2:
            x, bits = args
            # The legacy variable-range table's conservative envelope. For
            # every actual 0..25 width this is exact; larger widths retain
            # the legacy widest bound rather than adding an unexported axiom.
            body = conjunction(
                [
                    f"(< {x} {2**25})",
                    *([f"(<= {bits} 25)"] if candidate else []),
                    *[f"(=> (= {bits} {k}) (< {x} {2**k}))" for k in range(25)],
                ]
            )
        elif row["id"] == 6 and len(args) == 4:
            x, y, z, operation = args
            xor = f"(bv2int (bvxor ((_ int2bv 8) {x}) ((_ int2bv 8) {y})))"
            body = conjunction(
                [
                    f"(< {x} 256)",
                    f"(< {y} 256)",
                    disjunction(
                        [
                            conjunction([f"(= {operation} 0)", f"(= {z} 0)"]),
                            conjunction([f"(= {operation} 1)", f"(= {z} {xor})"]),
                        ]
                    ),
                ]
            )
        else:
            raise Unsupported(
                f"lookup bus {row['id']} needs an explicit supported table configuration"
            )
        return f"(=> (not {self.zero(row['mult'], candidate)}) {body})"

    def fact(self, fact):
        if fact.kind == "polynomial":
            return self.zero(fact.payload)
        if fact.kind == "lookup":
            return self.lookup(fact.payload)
        name, lo, hi, values = fact.payload
        symbol = self.symbols[name]
        parts = [f"(<= {lo} {symbol})", f"(<= {symbol} {hi})"]
        if values is not None:
            parts.append(disjunction([f"(= {symbol} {v})" for v in values]))
        return conjunction(parts)


@dataclass
class Export:
    source: str
    goal: str
    replay: str
    metadata: dict


def export_case(case, context, *, p=BABYBEAR, max_rows=256, rounds=4, timeout_ms=3000):
    if not is_prime(p):
        raise Unsupported("field modulus must be a prime below 2^64")
    if type(timeout_ms) is not int or not 1 <= timeout_ms <= 5000:
        raise Unsupported("diagnostic timeout must be 1..5000 milliseconds")
    facts, reference_names, omitted_buses = source_facts(context, p)
    definitions = case.get("definitions", {})
    if not isinstance(definitions, dict):
        raise Unsupported("candidate definitions must be a dictionary")
    encoder = Encoder(p, reference_names, definitions)
    if case.get("query") is not None:
        predicate = encoder.zero(case["query"], candidate=True)
        goal_kind = "field equality"
    elif "lookup" in case:
        predicate = encoder.lookup(case["lookup"], candidate=True)
        goal_kind = "gated lookup semantics"
    else:
        raise Unsupported(
            "residual has neither a polynomial query nor a supported lookup"
        )
    selected, used, cone = source_cone(facts, encoder.used_goal_names, max_rows, rounds)
    # A source-only name in a flat definition must exist in the reference.
    if not encoder.used_goal_names <= reference_names:
        raise Unsupported("candidate definition references a non-reference column")
    used.update(encoder.used_goal_names)
    prefix = [
        "; Diagnostic only: SAT of this source slice is not a whole-program model.",
        f"; case {json.dumps(case.get('id'))}",
        f"; named model assumptions {json.dumps(context.get('assumptions', []))}",
        f"; source cone {json.dumps(cone, sort_keys=True)}",
        "(set-logic ALL)",
        f"(set-option :timeout {timeout_ms})",
        "(set-option :random-seed 0)",
    ]
    for name in sorted(used):
        symbol = encoder.symbols[name]
        prefix += [
            f"; reference {json.dumps(name)}",
            f"(declare-const {symbol} Int)",
            f"(assert (and (<= 0 {symbol}) (< {symbol} {p})))",
        ]
    for fact in selected:
        prefix += [
            f"; {fact.key} {json.dumps(fact.tags)}",
            f"(assert {encoder.fact(fact)})",
        ]
    prefix = "\n".join(prefix) + "\n"
    suffix = ["(push 1)"]
    suffix += [f"(declare-const {symbol} Int)" for symbol in encoder.auxiliary.values()]
    suffix += [
        f"(assert {constraint})" for constraint in encoder.definition_constraints
    ]
    suffix += [
        f"(assert (not {predicate}))",
        "(check-sat)",
        "(get-info :reason-unknown)",
        "(pop 1)",
    ]
    suffix = "\n".join(suffix) + "\n"
    metadata = {
        "case_id": case.get("id"),
        "prime": p,
        "diagnostic_only": True,
        "goal_kind": goal_kind,
        "cone": cone,
        "assumptions": context.get("assumptions", []),
        "sources": [{"key": f.key, "kind": f.kind, "tags": f.tags} for f in selected],
        "omitted_reference_buses": omitted_buses,
        "candidate_constraints_added_as_premises": False,
        "candidate_definitions_apply_to": "goal only",
        "candidate_definitions": definitions,
        "symbol_names": {encoder.symbols[n]: n for n in sorted(used)},
        "lookup_semantics": "bus3 legacy width envelope; bus6 exact byte xor; both gated",
    }
    return Export(
        prefix + "(check-sat)\n(get-info :reason-unknown)\n",
        prefix + suffix,
        prefix
        + '(echo "SOURCE: require sat before interpreting the goal")\n(check-sat)\n(get-info :reason-unknown)\n'
        + '(echo "NEGATED GOAL: unsat establishes implication by this source slice")\n'
        + suffix,
        metadata,
    )


def find_z3(path=None):
    candidates = (
        [Path(path)] if path else sorted((ROOT.parent / "z3" / "bin").glob("z3-*"))
    )
    for candidate in candidates:
        if candidate.is_file():
            return candidate.resolve()
    raise Unsupported(
        "no installed Z3 binary found; supply --z3 with an existing local binary"
    )


def solve_script(binary, script, timeout_ms):
    started = time.perf_counter()
    try:
        completed = subprocess.run(
            [str(binary), "-in", "-smt2", f"-t:{timeout_ms}"],
            input=script,
            text=True,
            capture_output=True,
            timeout=timeout_ms / 1000 + 1,
            check=False,
        )
        statuses = [
            line.strip()
            for line in completed.stdout.splitlines()
            if line.strip() in ("sat", "unsat", "unknown")
        ]
        malformed = (
            completed.returncode != 0
            or "(error" in completed.stdout
            or len(statuses) != 1
        )
        return {
            "status": "error" if malformed else statuses[0],
            "seconds": round(time.perf_counter() - started, 6),
            "returncode": completed.returncode,
            "stdout": completed.stdout[-4000:],
            "stderr": completed.stderr[-4000:],
            "solver_checks": 1,
            "process_invocations": 1,
        }
    except subprocess.TimeoutExpired:
        return {
            "status": "wall-timeout",
            "seconds": round(time.perf_counter() - started, 6),
            "solver_checks": 1,
            "process_invocations": 1,
        }
    except OSError as error:
        return {
            "status": "launch-error",
            "error": str(error),
            "seconds": round(time.perf_counter() - started, 6),
            "solver_checks": 0,
            "process_invocations": 1,
        }


def diagnose(export, binary, *, timeout_ms=3000):
    source = solve_script(binary, export.source, timeout_ms)
    result = {"source": source, "negated_goal": None}
    if source["status"] != "sat":
        result["classification"] = (
            "inconsistent-reference-slice"
            if source["status"] == "unsat"
            else "source-precheck-inconclusive"
        )
    else:
        goal = solve_script(binary, export.goal, timeout_ms)
        result["negated_goal"] = goal
        result["classification"] = {
            "unsat": "implied-by-reference-slice",
            "sat": "countermodel-to-reference-slice-only",
        }.get(goal["status"], "inconclusive")
    checks = [r for r in (result["source"], result["negated_goal"]) if r]
    result["diagnostic_smt_checks"] = sum(r["solver_checks"] for r in checks)
    result["diagnostic_process_invocations"] = sum(
        r["process_invocations"] for r in checks
    )
    result["diagnostic_seconds"] = round(sum(r["seconds"] for r in checks), 6)
    return result


def run(args):
    inventory = json.loads(args.input.read_text())
    context_path = args.contexts or Path(inventory["context_file"])
    contexts = json.loads(context_path.read_text())
    cases = [
        c
        for c in inventory["residuals"]
        if (not args.ids or c["id"] in args.ids)
        and (not args.passes or c["pass"] in args.passes)
    ]
    if args.ids and set(args.ids) - {c["id"] for c in cases}:
        raise Unsupported("requested case IDs missing from the inventory/filter")
    cases = cases[: args.limit] if args.limit else cases
    binary = None if args.export_only else find_z3(args.z3)
    output = {
        "diagnostic_only": True,
        "input": str(args.input),
        "input_sha256": hashlib.sha256(args.input.read_bytes()).hexdigest(),
        "context_file": str(context_path),
        "context_sha256": hashlib.sha256(context_path.read_bytes()).hexdigest(),
        "solver": str(binary) if binary else None,
        "solver_sha256": hashlib.sha256(binary.read_bytes()).hexdigest()
        if binary
        else None,
        "proof_run_smt_calls": inventory.get("meta", {}).get("smt_calls"),
        "records": [],
    }
    args.artifacts.mkdir(parents=True, exist_ok=True)
    for case in cases:
        row = {k: case.get(k) for k in ("id", "pass", "direction", "kind", "reason")}
        try:
            export = export_case(
                case,
                contexts[case["context"]],
                p=args.prime,
                max_rows=args.max_rows,
                rounds=args.rounds,
                timeout_ms=args.timeout_ms,
            )
            stem = args.artifacts / hashlib.sha256(case["id"].encode()).hexdigest()[:20]
            replay_path = stem.with_suffix(".smt2")
            replay_path.write_text(export.replay)
            metadata_path = stem.with_suffix(".json")
            metadata_path.write_text(json.dumps(export.metadata, indent=2) + "\n")
            row.update(
                export_metadata=str(metadata_path),
                replay=str(replay_path),
                cone=export.metadata["cone"],
            )
            row.update(
                {"classification": "exported-only", "diagnostic_smt_checks": 0}
                if binary is None
                else diagnose(export, binary, timeout_ms=args.timeout_ms)
            )
        except (Unsupported, KeyError, RecursionError) as error:
            row.update(
                classification="unsupported-export",
                error=str(error),
                diagnostic_smt_checks=0,
            )
        output["records"].append(row)
        print(
            case["id"],
            row["classification"],
            row.get("diagnostic_seconds", 0),
            flush=True,
        )
    output["diagnostic_smt_checks"] = sum(
        r["diagnostic_smt_checks"] for r in output["records"]
    )
    output["diagnostic_process_invocations"] = sum(
        r.get("diagnostic_process_invocations", 0) for r in output["records"]
    )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(output, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--contexts", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument(
        "--artifacts", type=Path, default=Path("reports/smt-diagnostics")
    )
    parser.add_argument("--id", dest="ids", action="append", default=[])
    parser.add_argument("--passes", nargs="*", default=[])
    parser.add_argument("--limit", type=int, default=12)
    parser.add_argument("--prime", type=int, default=BABYBEAR)
    parser.add_argument("--max-rows", type=int, default=256)
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--timeout-ms", type=int, default=3000)
    parser.add_argument("--z3", type=Path)
    parser.add_argument("--export-only", action="store_true")
    run(parser.parse_args())
