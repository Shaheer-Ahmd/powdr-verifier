"""Certificates as JSON: what one run's file holds, and that it is well formed."""

import json

from src.polysolver import Implied, PolySolver, Unknown, VarTable
from src.polysolver import poly as P
from src.polysolver.certificate import encode
from src.polysolver.proof import COMBINED, LEAVES, RULES, EqZero, InDomain, Log, Written

p = 2013265921


def term_vars(t) -> list[int]:
    """The variable indices of an encoded term; none for one as written."""
    return [] if isinstance(t, dict) else [v for _, mono in t for v, _ in mono]


def fact_vars(f: dict) -> list[int]:
    k = f["kind"]
    if k in ("eq0", "ne0", "in"):
        return term_vars(f["e"])
    if k == "gated":
        return term_vars(f["g"]) + term_vars(f["e"])
    if k == "onehot":
        return f["xs"]
    if k == "case":
        return [f["f"], *term_vars(f["c"]), *term_vars(f["a"]), *term_vars(f["b"])]
    if k == "anyof":
        return [v for o in f["options"] for g in o for v in fact_vars(g)]
    return []


def well_formed(cert: dict) -> None:
    """Checks every certificate must pass: JSON, premises first, known rules, answers' proofs present."""
    assert json.loads(json.dumps(cert)) == cert
    assert cert["format"] == "polysolver-certificate" and cert["version"] == 1
    seen = set()
    for e in cert["entries"]:
        assert e["rule"] in RULES | COMBINED | LEAVES, e["rule"]
        assert e["rule"] not in LEAVES or not e["premises"], e
        assert all(q in seen for q in e["premises"]), e  # every premise comes first
        assert all(0 <= v < len(cert["variables"]) for v in fact_vars(e["fact"])), e
        seen.add(e["id"])
    for a in cert["answers"]:
        assert a["proof"] is None or a["proof"] in seen


def test_shared_entries_are_written_once():
    log, table = Log(), VarTable()
    x, y = table.var("x"), table.var("y")
    xt = P.freeze(P.var_poly(x))
    a = log.leaf("Input", InDomain(xt, 0, 255), tag="rx")
    b = log.leaf("Input", InDomain(xt, 3, 300), tag="rx2")
    m = log.derive("Meet", InDomain(xt, 3, 255), (a, b))
    c = log.leaf("Input", EqZero(Written.of([["y", "-", "x"], "-", 1])), tag="c")
    log.leaf("Input", EqZero(P.freeze(P.var_poly(y))), tag="unused")  # reached by no answer
    cert = encode(log, table, p, [("one", "implied", m), ("two", "implied", m), ("three", "implied", c)])
    well_formed(cert)
    assert [e["id"] for e in cert["entries"]] == [a, b, m, c]
    assert cert["variables"] == ["x"]  # c is as written: its names are its own
    assert cert["entries"][2] == {
        "id": m,
        "rule": "Meet",
        "premises": [a, b],
        "fact": {"kind": "in", "e": [[1, [[0, 1]]]], "lo": 3, "hi": 255},
        "data": {},
    }
    assert cert["entries"][3]["fact"] == {"kind": "eq0", "e": {"written": [["y", "-", "x"], "-", 1]}}


def test_an_inverse_names_its_polynomial():
    log, table = Log(), VarTable()
    d, inv = table.var("d"), table.fresh("inv")
    e = log.leaf("Input", EqZero(P.freeze(P.add(P.var_poly(inv), P.const(1, p), p, -1))), tag="c")
    cert = encode(log, table, p, [("q", "implied", e)], inverse_of={inv: P.var_poly(d)})
    well_formed(cert)
    assert cert["variables"] == ["inv#0", "d"] and cert["inverses"] == {"0": [[1, [[1, 1]]]]}


def test_a_run_lists_its_inputs_names_and_holes():
    # The run of the rule calculus's example: 3x - 6 = 0, y + z - 100x - 100 = 0,
    # 0 <= y <= 255, and the caller's equation y = 100x + 100 - z.
    s = PolySolver(VarTable(), declared=["x", "y", "z", "a", "b"])
    s.add_premise([[3, "*", "x"], "-", 6], "c0")
    s.add_premise([["y", "+", "z"], "-", [[100, "*", "x"], "+", 100]], "c1")
    s.add_range("y", 0, 255, "ry")
    s.add_solved_all([("y", [[[100, "*", "x"], "+", 100], "-", "z"], "h:y")])
    s.add_range_of(["a", "+", "b"], 0, 7, "rab")
    z, x = s.table.var("z"), s.table.var("x")
    # No query records its proof yet: stand in with store records' entries.
    answers = [
        ("z's range", Implied("trivial", proof=s._domains[z].entry)),
        ("x's value", Implied("trivial", proof=s._solved_entry[x])),
        ("named", Implied("trivial", proof=s._domains[s.table.var("#range:rab")].entry)),
        ("open", Unknown("no")),
    ]
    cert = s.certificate(answers)
    well_formed(cert)
    rules = {e["id"]: e["rule"] for e in cert["entries"]}
    by_id = {e["id"]: e for e in cert["entries"]}
    assert rules[s._solved_entry[x]] == "Pin"
    assert rules[s._domains[z].entry] == "Hole"  # Transfer does not record itself yet
    # A Hole is a leaf: it names what it rests on in its tags, and cites no entry.
    hole = by_id[s._domains[z].entry]
    assert hole["data"]["site"] == "_rule_rt" and {"ry", "h:y"} <= set(hole["data"]["tags"])
    assert {e["data"].get("tag") for e in cert["entries"] if e["rule"] == "Input"} == {"rab"}
    assert cert["fresh"] == [cert["variables"].index("#range:rab")]
    assert cert["answers"][3] == {"name": "open", "verdict": "unknown", "proof": None}
