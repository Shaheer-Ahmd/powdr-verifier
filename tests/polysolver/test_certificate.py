"""Certificates as JSON: what one run's file holds, and that it is well formed."""

import json

from src.polysolver import AnyOf, Bounded, Cond, Implied, PolySolver, Unknown, VarTable, Zero
from src.polysolver import poly as P
from src.polysolver.certificate import encode
from src.polysolver.proof import LEAVES, RULES, EqZero, IntRange, InSet, Log, NonZero, Range, Written

from .test_query_split import PRODUCTS, alignment

p = 2013265921


def term_vars(t) -> list[int]:
    """The variable indices of an encoded term; none for one as written."""
    return [] if isinstance(t, dict) else [v for _, mono in t for v, _ in mono]


def branch_vars(b) -> list[int]:
    """The variable indices of an encoded branch: a term, or a Case {"c", "a", "b"}."""
    if isinstance(b, dict) and "c" in b:
        return [*term_vars(b["c"]), *branch_vars(b["a"]), *branch_vars(b["b"])]
    return term_vars(b)


def fact_vars(f: dict) -> list[int]:
    k = f["kind"]
    if k in ("eq0", "ne0", "range", "set", "irange"):
        return term_vars(f["e"])
    if k == "gated":
        return term_vars(f["g"]) + term_vars(f["e"])
    if k == "onehot":
        return f["xs"]
    if k == "case":
        return [f["f"], *term_vars(f["c"]), *branch_vars(f["a"]), *branch_vars(f["b"])]
    if k == "anyof":
        return [v for o in f["options"] for g in o for v in fact_vars(g)]
    return []


def well_formed(cert: dict) -> None:
    """Checks every certificate must pass: JSON, premises first, known rules, answers' proofs present."""
    assert json.loads(json.dumps(cert)) == cert
    assert cert["format"] == "polysolver-certificate" and cert["version"] == 2
    seen: dict[int, dict] = {}
    for e in cert["entries"]:
        assert e["rule"] in RULES | LEAVES, e["rule"]
        assert e["rule"] not in LEAVES or not e["premises"], e
        assert all(q in seen for q in e["premises"]), e  # every premise comes first
        assert all(0 <= v < len(cert["variables"]) for v in fact_vars(e["fact"])), e
        if e["rule"] == "Rewrite":  # the equation x - t = 0, then the fact it rewrites
            assert len(e["premises"]) == 2 and seen[e["premises"][0]]["fact"]["kind"] == "eq0", e
            assert 0 <= e["data"]["x"] < len(cert["variables"]), e
        if e["rule"] == "Split":  # one Assume leaf per premise, listed before it
            gone = e["data"]["discharges"]
            assert len(gone) == len(e["premises"]) and all(seen[d]["rule"] == "Assume" for d in gone), e
        if e["rule"] == "Cases":  # per case, one Assume leaf per variable, listed before it
            vs, cases, gone = e["data"]["vars"], e["data"]["cases"], e["data"]["discharges"]
            assert all(0 <= v < len(cert["variables"]) for v in vs), e
            assert len(gone) == len(cases) <= len(e["premises"]) - len(vs), e
            assert all(len(a) == len(ls) == len(vs) for a, ls in zip(cases, gone, strict=True)), e
            assert all(seen[d]["rule"] == "Assume" for ls in gone for d in ls), e
        if e["rule"] == "Define":  # one premise, of its fact; r, a fresh name, and its Name leaf
            (leaf,) = e["data"]["discharges"]
            assert len(e["premises"]) == 1 and seen[e["premises"][0]]["fact"] == e["fact"], e
            assert seen[leaf]["rule"] == "Name" and e["data"]["r"] in cert["fresh"], e
        if e["rule"] == "AnyOf":  # the facts of option i, in order
            option = e["fact"]["options"][e["data"]["i"]]
            assert [seen[q]["fact"] for q in e["premises"]] == option, e
        seen[e["id"]] = e
    for a in cert["answers"]:
        assert a["proof"] is None or a["proof"] in seen


def open_leaves(cert: dict, root: int) -> set[int]:
    """The leaves an answer's proof rests on, read from the certificate: less those a Split, Cases or Define discharges."""
    by_id = {e["id"]: e for e in cert["entries"]}
    below: dict[int, set[int]] = {}
    for e in cert["entries"]:  # premises first
        if e["rule"] in LEAVES:
            below[e["id"]] = {e["id"]}
            continue
        sets = [set(below[q]) for q in e["premises"]]
        gone = e["data"].get("discharges", []) if e["rule"] in ("Split", "Cases", "Define") else []
        for k, d in enumerate(gone):
            sets[len(sets) - len(gone) + k] -= {d} if isinstance(d, int) else set(d)
        below[e["id"]] = set().union(*sets)
    return {j for j in below[root] if j in by_id}


def test_shared_entries_are_written_once():
    log, table = Log(), VarTable()
    x, y = table.var("x"), table.var("y")
    xt = P.freeze(P.var_poly(x))
    a = log.leaf("Input", Range(xt, 0, 255), tag="rx")
    b = log.leaf("Input", Range(xt, 3, 300), tag="rx2")
    m = log.derive("Meet", Range(xt, 3, 255), (a, b))
    c = log.leaf("Input", EqZero(Written.of([["y", "-", "x"], "-", 1])), tag="c")
    log.leaf("Input", EqZero(P.freeze(P.var_poly(y))), tag="unused")  # reached by no answer
    cert = encode(log, table, p, [("one", "implied", m), ("two", "implied", m), ("three", "implied", c)])
    well_formed(cert)
    assert [e["id"] for e in cert["entries"]] == [a, b, m, c]
    assert cert["variables"] == ["x", "y"]  # y occurs only in c, as written, and is listed too
    assert cert["entries"][2] == {
        "id": m,
        "rule": "Meet",
        "premises": [a, b],
        "fact": {"kind": "range", "e": [[1, [[0, 1]]]], "lo": 3, "hi": 255},
        "data": {},
    }
    assert cert["entries"][3]["fact"] == {"kind": "eq0", "e": {"written": [["y", "-", "x"], "-", 1]}}


def test_ranges_sets_and_integer_ranges():
    log, table = Log(), VarTable()
    x, y = table.var("x"), table.var("y")
    xt = P.freeze(P.var_poly(x))
    e = P.freeze(P.add(P.var_poly(y), P.const(3, p), p, -1))  # y - 3
    facts = [Range(xt, 0, 255), InSet(xt, frozenset({2, 0, 1})), IntRange(e, -3, 252)]
    ids = [log.leaf("Input", f, tag=f"f{i}") for i, f in enumerate(facts)]
    cert = encode(log, table, p, [(str(i), "implied", i) for i in ids])
    well_formed(cert)
    assert [e["fact"] for e in cert["entries"]] == [
        {"kind": "range", "e": [[1, [[0, 1]]]], "lo": 0, "hi": 255},
        {"kind": "set", "e": [[1, [[0, 1]]]], "values": [0, 1, 2]},
        {"kind": "irange", "e": [[1, [[1, 1]]], [p - 3, []]], "L": -3, "H": 252},
    ]


def test_an_inverse_names_its_polynomial():
    log, table = Log(), VarTable()
    d, inv = table.var("d"), table.fresh("inv")
    e = log.leaf("Input", EqZero(P.freeze(P.add(P.var_poly(inv), P.const(1, p), p, -1))), tag="c")
    cert = encode(log, table, p, [("q", "implied", e)], inverse_of={inv: P.var_poly(d)})
    well_formed(cert)
    assert cert["variables"] == ["inv#0", "d"] and cert["inverses"] == {"0": [[1, [[1, 1]]]]}


def test_a_name_in_a_written_expression_is_listed():
    # An inverse and an internal name that occur only in an expression as
    # written are still listed, so that "inverses" and "fresh" say what they are.
    log, table = Log(), VarTable()
    d, inv, r = table.var("d"), table.fresh("inv"), table.fresh("r")
    e = log.leaf("Input", EqZero(Written.of([["inv#0", "*", "d"], "-", "r#0"])), tag="c")
    cert = encode(log, table, p, [("q", "implied", e)], fresh={r}, inverse_of={inv: P.var_poly(d)})
    well_formed(cert)
    assert cert["variables"] == ["d", "inv#0", "r#0"]
    assert cert["fresh"] == [2] and cert["inverses"] == {"1": [[1, [[0, 1]]]]}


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
        ("z's range", Implied("trivial", proof=s._domains[z].range_entry)),
        ("x's value", Implied("trivial", proof=s._solved_entry[x])),
        ("named", Implied("trivial", proof=s._domains[s.table.var("#range:rab")].range_entry)),
        ("open", Unknown("no")),
    ]
    cert = s.certificate(answers)
    well_formed(cert)
    by_id = {e["id"]: e for e in cert["entries"]}
    assert by_id[s._solved_entry[x]]["rule"] == "Pin"
    # Transfer: y's range and y's equation y + z - 300 = 0 give N(y + z - 300)
    # = 0 (Interval, ExactZero), IntBound gives z's range, and z had no range:
    # Meet with FullRange.
    met = by_id[s._domains[z].range_entry]
    assert met["rule"] == "Meet" and by_id[met["premises"][0]]["rule"] == "FullRange"
    carried = by_id[met["premises"][1]]
    assert carried["rule"] == "IntBound" and carried["data"] == {"x": cert["variables"].index("z"), "w": 1}
    exact, rest = carried["premises"]
    assert by_id[exact]["rule"] == "ExactZero" and by_id[rest]["rule"] == "Interval"
    assert not any(e["rule"] == "Hole" for e in cert["entries"])
    assert {e["data"]["tag"] for e in cert["entries"] if e["rule"] == "Input"} == {"c0", "c1", "ry", "rab"}
    assert cert["fresh"] == [cert["variables"].index("#range:rab")]
    assert cert["answers"][3] == {"name": "open", "verdict": "unknown", "proof": None}


# The run of the rule calculus (3x - 6 = 0, y + z - 100x - 100 = 0, 0 <= y <= 255,
# and the caller's equation y = 100x + 100 - z), plus zw - 7 = 0. Checked by hand:
# Roots reads c0 as one factor 3x - 6 and gives x in {2}; Filter by FullRange
# keeps it as x's set (ids 1 to 3), Hull of it is x's range [2, 2] (id 4, which
# no answer reaches), and Pin reads the set (5). y's range is the caller's met
# with FullRange (7 to 9). x - 2 = 0 rewrites c1 to y + z - 300 = 0 (10), which
# is also y's accepted equation. Transfer (B4 row 4): Interval over y's range
# and z's FullRange gives -300 <= N(y + z - 300) <= p - 46 (11, 12), ExactZero
# gives N(y + z - 300) = 0 (13), Interval of the rest y - 300 gives [-300, -45]
# (14), and IntBound gives z in [45, 300] (15), met with z's FullRange (16).
# Each Rewrite reads one equation, first: c0 as asked is 0 = 0 with x - 2 = 0
# written back (19), and c1 as asked is 0 = 0 with y's equation written back,
# then x's (20, 21).
P_ = 2013265921
X = [[1, [[0, 1]]]]
Y = [[1, [[1, 1]]]]
Z = [[1, [[2, 1]]]]
YZ300 = [[1, [[1, 1]]], [1, [[2, 1]]], [P_ - 300, []]]  # y + z - 300
GOLDEN = [
    {"id": 0, "rule": "Input", "premises": [], "fact": {"kind": "eq0", "e": {"written": [[3, "*", "x"], "-", 6]}}, "data": {"tag": "c0"}},
    {"id": 1, "rule": "Roots", "premises": [0], "fact": {"kind": "set", "e": X, "values": [2]}, "data": {"c": 1, "factors": [[3, P_ - 6]]}},
    {"id": 2, "rule": "FullRange", "premises": [], "fact": {"kind": "range", "e": X, "lo": 0, "hi": P_ - 1}, "data": {}},
    {"id": 3, "rule": "Filter", "premises": [1, 2], "fact": {"kind": "set", "e": X, "values": [2]}, "data": {}},
    {"id": 5, "rule": "Pin", "premises": [3], "fact": {"kind": "eq0", "e": [[1, [[0, 1]]], [P_ - 2, []]]}, "data": {}},
    {"id": 6, "rule": "Input", "premises": [], "fact": {"kind": "eq0", "e": {"written": [["y", "+", "z"], "-", [[100, "*", "x"], "+", 100]]}}, "data": {"tag": "c1"}},
    {"id": 7, "rule": "Input", "premises": [], "fact": {"kind": "range", "e": Y, "lo": 0, "hi": 255}, "data": {"tag": "ry"}},
    {"id": 8, "rule": "FullRange", "premises": [], "fact": {"kind": "range", "e": Y, "lo": 0, "hi": P_ - 1}, "data": {}},
    {"id": 9, "rule": "Meet", "premises": [8, 7], "fact": {"kind": "range", "e": Y, "lo": 0, "hi": 255}, "data": {}},
    {"id": 10, "rule": "Rewrite", "premises": [5, 6], "fact": {"kind": "eq0", "e": YZ300}, "data": {"x": 0}},
    {"id": 11, "rule": "FullRange", "premises": [], "fact": {"kind": "range", "e": Z, "lo": 0, "hi": P_ - 1}, "data": {}},
    {"id": 12, "rule": "Interval", "premises": [9, 11], "fact": {"kind": "irange", "e": YZ300, "L": -300, "H": P_ - 46}, "data": {}},
    {"id": 13, "rule": "ExactZero", "premises": [10, 12], "fact": {"kind": "irange", "e": YZ300, "L": 0, "H": 0}, "data": {}},
    {"id": 14, "rule": "Interval", "premises": [9], "fact": {"kind": "irange", "e": [[1, [[1, 1]]], [P_ - 300, []]], "L": -300, "H": -45}, "data": {}},
    {"id": 15, "rule": "IntBound", "premises": [13, 14], "fact": {"kind": "range", "e": Z, "lo": 45, "hi": 300}, "data": {"x": 2, "w": 1}},
    {"id": 16, "rule": "Meet", "premises": [11, 15], "fact": {"kind": "range", "e": Z, "lo": 45, "hi": 300}, "data": {}},
    {"id": 17, "rule": "Input", "premises": [], "fact": {"kind": "eq0", "e": {"written": [["z", "*", "w"], "-", 7]}}, "data": {"tag": "c2"}},
    {"id": 18, "rule": "Zero", "premises": [], "fact": {"kind": "eq0", "e": []}, "data": {}},
    {"id": 19, "rule": "Rewrite", "premises": [5, 18], "fact": {"kind": "eq0", "e": {"written": [[3, "*", "x"], "-", 6]}}, "data": {"x": 0}},
    {"id": 20, "rule": "Rewrite", "premises": [10, 18], "fact": {"kind": "eq0", "e": {"written": [["y", "+", "z"], "-", [[100, "*", 2], "+", 100]]}}, "data": {"x": 1}},
    {"id": 21, "rule": "Rewrite", "premises": [5, 20], "fact": {"kind": "eq0", "e": {"written": [["y", "+", "z"], "-", [[100, "*", "x"], "+", 100]]}}, "data": {"x": 0}},
    {"id": 22, "rule": "Match", "premises": [17], "fact": {"kind": "eq0", "e": [[1, [[2, 1], [3, 1]]], [P_ - 7, []]]}, "data": {"c": 1}},
    {"id": 23, "rule": "Match", "premises": [22], "fact": {"kind": "eq0", "e": {"written": [[2, "*", ["z", "*", "w"]], "-", 14]}}, "data": {"c": 2}},
]


def test_the_run_of_the_rule_calculus():
    s = PolySolver(VarTable(), declared=["x", "y", "z", "w"])
    s.add_premise([[3, "*", "x"], "-", 6], "c0")
    s.add_premise([["y", "+", "z"], "-", [[100, "*", "x"], "+", 100]], "c1")
    s.add_range("y", 0, 255, "ry")
    s.add_solved_all([("y", [[[100, "*", "x"], "+", 100], "-", "z"], "h:y")])
    s.add_premise([["z", "*", "w"], "-", 7], "c2")
    queries = {
        "c0": [[3, "*", "x"], "-", 6],  # 0 once x := 2
        "c1": [["y", "+", "z"], "-", [[100, "*", "x"], "+", 100]],  # 0 once x := 2, y := 300 - z
        "2*c2": [[2, "*", ["z", "*", "w"]], "-", 14],  # rule N on c2
        "w = 1": ["w", "-", 1],  # not implied
    }
    answers = [(name, s.implies(q)) for name, q in queries.items()]
    x, z = s.table.var("x"), s.table.var("z")
    answers.append(("z in [45, 300]", Implied("interval", proof=s._domains[z].range_entry)))
    cert = s.certificate(answers)
    well_formed(cert)
    assert cert["variables"] == ["x", "y", "z", "w"] and cert["fresh"] == []
    assert cert["entries"] == GOLDEN
    assert [(a["name"], a["proof"]) for a in cert["answers"]] == [
        ("c0", 19), ("c1", 21), ("2*c2", 23), ("w = 1", None), ("z in [45, 300]", 16)
    ]
    # x's range [2, 2] is Hull of its set, an entry no answer reaches.
    hull = s.log[s._domains[x].range_entry]
    assert hull.rule == "Hull" and hull.premises == (3,) and hull.fact == Range(((((x, 1),), 1),), 2, 2)


def test_a_split_lists_the_assumptions_it_discharges():
    # m := (y = 0 ? (x = 0 ? 0 : 2) : 1), the goal m y - y = 0, x = 0 a
    # premise: rule I splits on y. The certificate lists the entries of each
    # fork that the answer reaches, its Assume leaf among them. The Case's
    # inner Case is written as {"c", "a", "b"}.
    s = PolySolver(VarTable(), declared=["x", "y"])
    s.add_premise("x", "c")
    s.propagate()
    defs = s.make_defs({"m": Cond("y", Cond("x", 0, 2), 1)})
    v = s.implies([["m", "*", "y"], "-", "y"], defs)
    cert = s.certificate([("a8", v)])
    well_formed(cert)
    by_id = {e["id"]: e for e in cert["entries"]}
    root = by_id[cert["answers"][0]["proof"]]
    assert root["rule"] == "Split"
    zero, nonzero = (by_id[d] for d in root["data"]["discharges"])
    assert zero["fact"]["kind"] == "eq0" and nonzero["fact"]["kind"] == "ne0"
    assert {e["rule"] for e in cert["entries"]} >= {"Def", "Assume", "CaseZero", "CaseNonzero", "Split"}
    cases = [e["fact"] for e in cert["entries"] if e["rule"] == "Def"]
    assert cases and all(c["kind"] == "case" and set(c["a"]) == {"c", "a", "b"} for c in cases)


def test_a_discharged_leaf_is_listed_even_if_its_premise_does_not_reach_it():
    log, table = Log(), VarTable()
    x, y = table.var("x"), table.var("y")
    xt, yt = P.freeze(P.var_poly(x)), P.freeze(P.var_poly(y))
    zero, nonzero = log.child(), log.child()
    psi0 = zero.leaf("Assume", EqZero(xt), tag="x = 0")
    psi1 = nonzero.leaf("Assume", NonZero(xt), tag="x != 0")
    goal = EqZero(yt)
    p0 = zero.hole(goal, site="_rule_s", tags=())
    p1 = nonzero.hole(goal, site="_rule_s", tags=())
    for fork, root, leaf in ((zero, p0, psi0), (nonzero, p1, psi1)):
        log.adopt(fork, root)
        log.adopt(fork, leaf)
    split = log.derive("Split", goal, (p0, p1), discharges=[psi0, psi1])
    cert = encode(log, table, p, [("q", "implied", split)])
    well_formed(cert)
    assert [e["id"] for e in cert["entries"]] == [psi0, psi1, p0, p1, split]
    assert cert["entries"][-1]["data"] == {"discharges": [psi0, psi1]}


def test_cases_lists_its_cases_and_every_leaf_it_discharges():
    # A8's second Cases example by rule QC: the Cases names its variables by
    # index, its four cases, and per case the Assume leaves it discharges,
    # all listed, though each case reads only some of them.
    s = alignment()
    v = s.implies(PRODUCTS)
    cert = s.certificate([("products", v)])
    well_formed(cert)
    (cases,) = [e for e in cert["entries"] if e["rule"] == "Cases"]
    names = [cert["variables"][i] for i in cases["data"]["vars"]]
    assert names == ["f0", "f1", "f2", "f3"]
    assert cases["data"]["cases"] == [[0, 0, 0, 2], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]
    by_id = {e["id"]: e for e in cert["entries"]}
    for a, leaves in zip(cases["data"]["cases"], cases["data"]["discharges"], strict=True):
        for i, c, leaf in zip(cases["data"]["vars"], a, leaves, strict=True):
            fact = by_id[leaf]["fact"]
            assert fact["kind"] == "eq0" and sorted(fact["e"]) == sorted([[1, [[i, 1]]], *([[p - c, []]] if c else [])])


def test_answers_rest_on_inputs_and_definitions_only():
    # One run with every answer kind: a goal about x and y from the name of
    # x + 2y (A4's Define example), a Bounded goal through a definition, an
    # AnyOf whose second option holds, and a conjunction. Each answer's
    # leaves, read from the certificate, are Input and Def leaves: the
    # Define entries discharge the Name leaf, which is listed, with r fresh.
    s = PolySolver(VarTable(), declared=["x", "y", "z"])
    s.add_range("x", 0, 255, "rx")
    s.add_range("y", 0, 255, "ry")
    name = s.add_range_of(["x", "+", [2, "*", "y"]], 0, 3, "chk")
    s.add_premise(["z", "-", ["x", "+", 1]], "c")
    s.add_solved_all([("z", ["x", "+", 1], "h:z")])
    defs = s.make_defs({"f": ["z", "+", "y"]})
    answers = [
        ("x + y", s.bounded(["x", "+", "y"], 4)),
        ("f", s.bounded("f", 5, defs)),
        ("any", s.entails([AnyOf((("no", (Zero("x"),)), ("yes", (Bounded("z", 4), Zero([["z", "-", "x"], "-", 1])))))])),
        ("both", s.entails([Bounded("y", 1), Zero(["z", "-", ["x", "+", 1]])])),
    ]
    assert all(isinstance(v, Implied) for _, v in answers)
    cert = s.certificate(answers)
    well_formed(cert)
    by_id = {e["id"]: e for e in cert["entries"]}
    rules = {e["rule"] for e in cert["entries"]}
    assert {"Define", "AnyOf", "Weaken", "Reduce", "Interval", "Name", "Def"} <= rules
    for a in cert["answers"]:
        kinds = {by_id[j]["rule"] for j in open_leaves(cert, a["proof"])}
        assert kinds <= {"Input", "Def"}, (a["name"], kinds)
    assert cert["fresh"] == [cert["variables"].index(name)]
    # Each answer that reads x's or y's range rests on the name: its root is
    # Define, over the rule that answered.
    under = []
    for a in cert["answers"]:
        e = by_id[a["proof"]]
        while e["rule"] == "Define":
            e = by_id[e["premises"][0]]
        under.append((e["rule"], e["data"]))
    assert under == [("Weaken", {}), ("Weaken", {}), ("AnyOf", {"i": 1}), ("AnyOf", {"i": 0})]
    assert by_id[cert["answers"][0]["proof"]]["rule"] == "Define"
