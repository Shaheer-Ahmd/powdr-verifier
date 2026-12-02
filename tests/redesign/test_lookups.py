"""lookups: every Case agrees with is_row, and both sides read the same cases."""

import itertools

import pytest

from src.polysolver import BABYBEAR, Bounded, Cond, PolySolver, Quotient, VarTable, Zero, poly
from src.redesign import lookups as L

P = BABYBEAR
BYTES = [0, 1, 2, 127, 128, 254, 255, 256, 300]
PROGRAM = {100: (529, 7), 104: (530, 0)}


def lookup(bus, *args, mult=1):
    return {"id": bus, "mult": mult, "args": list(args)}


def ev(e, env):
    return poly.expand(e, lambda n: poly.const(env[n], P), P).get((), 0)


def written(e):
    return e if isinstance(e, int) else None


def true(g, env):
    """A goal holds under the assignment."""
    if isinstance(g, Zero):
        return ev(g.e, env) == 0
    assert isinstance(g, Bounded)
    return ev(g.e, env) <= g.hi


def check_case(c, bus, env, args, program=None):
    """For one assignment: if the case is selected, it agrees with is_row as it claims."""
    if not all(true(g, env) for g in c.when):
        return False
    row = L.is_row(bus, [ev(a, env) for a in args], program)
    holds = all(true(g, env) for g in c.row)
    if row:
        assert holds, (c.name, env)  # => : sound as a premise
    if c.exact and holds:
        assert row, (c.name, env)  # <= : sound as a proof
    return True


# Argument patterns: a variable, or a constant written in. Each pattern gets
# its own cases (value() reads the written constants), checked on a grid.
XOR_PATTERNS = [
    ("x", "y", "z", 1), ("x", 0, "z", 1), (0, "y", "z", 1), ("x", 255, "z", 1),
    (255, "y", "z", 1), ("x", "y", 0, 1), ("x", "x", "z", 1), (3, 5, "z", 1),
    ("x", "y", "z", 0), ("x", "y", "z", "o"),
]


@pytest.mark.parametrize("pattern", XOR_PATTERNS)
def test_bitwise_cases_agree_with_is_row(pattern):
    names = sorted({a for a in pattern if isinstance(a, str)})
    bi = lookup(L.BITWISE_LOOKUP, *pattern)
    cs = L.cases(bi, written)
    if "o" in names:  # op unknown: no case can be picked
        assert cs == []
        return
    assert cs
    selected = set()
    envs = [dict(zip(names, vals)) for vals in itertools.product(BYTES, repeat=len(names))]
    # Also z = x xor y (and one off), so the rows themselves are in the grid.
    for x, y in itertools.product(BYTES, BYTES):
        for dz in (0, 1):
            full = {"x": x, "y": y, "z": (x ^ y) + dz}
            envs.append({n: full[n] for n in names})
    for env in envs:
        for c in cs:
            if check_case(c, bi["id"], env, bi["args"]):
                selected.add(c.name)
    assert selected  # some case was selected and checked


@pytest.mark.parametrize("bits", [0, 1, 2, 8, 17])
def test_range_cases_agree_with_is_row(bits):
    bi = lookup(L.VARIABLE_RANGE_CHECKER, "x", bits)
    cs = L.cases(bi, written)
    assert cs
    hi = 2**bits
    for x in {0, 1, 2, hi - 1, hi, hi + 1, P - 1}:
        for c in cs:
            check_case(c, bi["id"], {"x": x}, bi["args"])


def test_range_wider_than_max_bits_has_no_case():
    assert L.cases(lookup(L.VARIABLE_RANGE_CHECKER, "x", L.MAX_BITS + 1), written) == []


def test_tuple_cases_agree_with_is_row():
    bi = lookup(L.TUPLE_RANGE_CHECKER, "x", "y")
    (c,) = L.cases(bi, written)
    for x, y in itertools.product([0, 255, 256], [0, 2047, 2048]):
        check_case(c, bi["id"], {"x": x, "y": y}, bi["args"])


def test_program_cases_agree_with_is_row():
    bi = lookup(L.PC_LOOKUP, 100, "op", "a")
    (c,) = L.cases(bi, written, PROGRAM)
    for op, a in itertools.product([528, 529, 530], [0, 7, 8]):
        check_case(c, bi["id"], {"op": op, "a": a}, bi["args"], PROGRAM)
    assert L.cases(bi, written) == []  # no program: no case
    assert L.cases(lookup(L.PC_LOOKUP, 108, "op", "a"), written, PROGRAM) == []  # not covered
    assert L.cases(lookup(L.PC_LOOKUP, 100, "op"), written, PROGRAM) == []  # wrong length
    assert L.cases(lookup(L.PC_LOOKUP, "pc", "op", "a"), written, PROGRAM) == []  # pc unknown


def test_bound_reads_the_exact_cases():
    assert L.bound(lookup(L.VARIABLE_RANGE_CHECKER, "x", 8), 0) == 256
    assert L.bound(lookup(L.TUPLE_RANGE_CHECKER, "x", "y"), 1) == 2048
    assert L.bound(lookup(L.BITWISE_LOOKUP, "x", "y", "z", 1), 0) == 256
    assert L.bound(lookup(L.BITWISE_LOOKUP, "x", "y", "z", 1), 2) is None  # z: not exact
    assert L.bound(lookup(L.PC_LOOKUP, 100, "op"), 1) is None


# ------------------------------------------------------------ both sides


def solver(names, premises=(), ranges=()):
    s = PolySolver(VarTable(), declared=names)
    for i, e in enumerate(premises):
        s.add_premise(e, f"p{i}")
    for x, hi in ranges:
        s.add_range(x, 0, hi, f"r:{x}")
    s.propagate()
    return s


def test_semantic_constant_selects_the_case_on_both_sides():
    # y is a column pinned to 0, not a written 0: xor gives z = x.
    s = solver(["x", "y", "z"], premises=["y"])
    L.assume(s, "r", [lookup(L.BITWISE_LOOKUP, "x", "y", "z", 1)])
    assert s.implies(["z", "-", "x"]).__class__.__name__ == "Implied"
    assert s.interval("z")[:2] == (0, 255)  # and the ranges
    # The goal side picks the same case.
    t = solver(["x", "y", "z"], premises=["y", ["z", "-", "x"]], ranges=[("x", 255)])
    proved = L.prove(t, lookup(L.BITWISE_LOOKUP, "x", "y", "z", 1))
    assert proved is not None and proved.case == "xor-y0"


def test_assumed_lookup_proves_itself_renamed():
    # As in the sweep: candidate columns a2, b2, c2 are defined over the reference's.
    ref = [lookup(L.BITWISE_LOOKUP, "a", "b", "c", 1)]
    s = solver(["a", "b", "c"], premises=[["b", "-", 255]])
    L.assume(s, "r", ref)
    defs = s.make_defs({"a2": "a", "b2": "b", "c2": "c"})
    proved = L.prove(s, lookup(L.BITWISE_LOOKUP, "a2", "b2", "c2", 1), defs)
    assert proved is not None and proved.case == "xor-y255"
    # A wrong z is not proved.
    defs = s.make_defs({"a2": "a", "b2": "b", "c2": ["c", "+", 1]})
    assert L.prove(s, lookup(L.BITWISE_LOOKUP, "a2", "b2", "c2", 1), defs) is None


def test_gated_lookup_gives_gated_facts_and_no_ranges():
    s = solver(["x", "z", "m"])
    L.assume(s, "r", [lookup(L.BITWISE_LOOKUP, "x", 0, "z", 1, mult="m")])
    assert s.interval("z") is None and s.interval("x") is None
    assert s.implies(["m", "*", ["z", "-", "x"]]).__class__.__name__ == "Implied"
    assert s.implies(["z", "-", "x"]).__class__.__name__ == "Unknown"


def test_a_range_check_on_a_product_is_named_and_read_once_linear():
    # [x * y, 3]: the fresh name r gets [0, 7] with r - x y = 0. Nothing reads
    # that while y is free; once y = 2, it is r - 2 x = 0, and IB gives x.
    s = solver(["x", "y"], ranges=[("x", 255)])
    L.assume(s, "r", [lookup(L.VARIABLE_RANGE_CHECKER, ["x", "*", "y"], 3)])
    assert s.interval("x")[:2] == (0, 255)
    s.add_premise(["y", "-", 2], "y2")
    s.propagate()
    assert s.interval("x")[:2] == (0, 3)


def test_a_gated_bound_on_a_bare_variable_opens_on_its_domain():
    s = solver(["x", "m"], premises=[["m", "*", ["m", "-", 1]]])
    L.assume(s, "r", [lookup(L.VARIABLE_RANGE_CHECKER, "x", 3, mult="m")])
    assert s.interval("x") is None
    s.add_premise(["m", "-", 1], "on")
    s.propagate()
    assert s.interval("x")[:2] == (0, 7)


def test_zero_mult_gives_nothing():
    s = solver(["x", "z", "m"], premises=["m"])
    L.assume(s, "r", [lookup(L.BITWISE_LOOKUP, "x", 0, "z", 1, mult="m")])
    assert s.interval("x") is None


def test_program_case_needs_the_program_and_a_known_pc():
    bi = lookup(L.PC_LOOKUP, "pc", "op", "a", mult="m")
    s = solver(["pc", "op", "a", "m"], premises=[["pc", "-", 100], ["m", "-", 1]])
    L.assume(s, "r", [bi])  # no program: nothing
    assert s.implies(["op", "-", 529]).__class__.__name__ == "Unknown"
    L.assume(s, "r", [bi], program=PROGRAM)
    assert s.implies(["op", "-", 529]).__class__.__name__ == "Implied"
    assert s.implies(["a", "-", 7]).__class__.__name__ == "Implied"
    # Goal side: the same lookup is proved from the program row.
    proved = L.prove(s, bi, program=PROGRAM)
    assert proved is not None and proved.case == "pc100"
    assert L.prove(s, bi) is None  # untrusted: no program, no proof


def test_gated_candidate_lookup_is_proved_where_mult_is_nonzero():
    # The reference gives z = x only where m != 0; the candidate's lookup has
    # the same gate, so it holds: m != 0 => (x, 0, z, xor) is a row.
    s = solver(["x", "z", "m"], premises=[["m", "*", ["z", "-", "x"]]], ranges=[("x", 255)])
    bi = lookup(L.BITWISE_LOOKUP, "x", 0, "z", 1, mult="m")
    proved = L.prove(s, bi)
    assert proved is not None and proved.case == "xor-y0-gated"
    # Ungated (mult 1), the same premises do not give a row.
    assert L.prove(s, lookup(L.BITWISE_LOOKUP, "x", 0, "z", 1)) is None


def test_gating_keeps_bounded_goals_unconditional():
    # A range cannot be gated: without x's range the gated case is not proved.
    s = solver(["x", "z", "m"], premises=[["m", "*", ["z", "-", "x"]]])
    assert L.prove(s, lookup(L.BITWISE_LOOKUP, "x", 0, "z", 1, mult="m")) is None


def test_gate_must_match_the_premise():
    # z = x where n != 0 says nothing where m != 0.
    s = solver(["x", "z", "m", "n"], premises=[["n", "*", ["z", "-", "x"]]], ranges=[("x", 255)])
    assert L.prove(s, lookup(L.BITWISE_LOOKUP, "x", 0, "z", 1, mult="m")) is None


def test_mult_implied_zero_proves_any_lookup():
    s = solver(["x", "m"], premises=["m"])
    proved = L.prove(s, lookup(L.VARIABLE_RANGE_CHECKER, "x", 8, mult="m"))
    assert proved is not None and proved.case == "mult-zero"
    # A constant mult is never gated: x has no range, so nothing is proved.
    assert L.prove(s, lookup(L.VARIABLE_RANGE_CHECKER, "x", 8)) is None


def one_limb_comparator(flag_if_one):
    """A one-byte "b < 1" gadget's range check, with conditional definitions.

    m flags the limb unless b = 1 (``flag_if_one`` flips that), and dv is
    1 where b = 0, else b - 1. The send has mult m and args [dv - 1, 0, 0, 0]:
    where b = 1, dv - 1 = -1 is not a byte, so only m = 0 makes it hold.
    """
    s = solver(["b"], ranges=[("b", 255)])
    m = Cond(["b", "-", 1], 1, 0) if flag_if_one else Cond(["b", "-", 1], 0, 1)
    defs = s.make_defs({"m": m, "dv": Cond("b", 1, Quotient(["b", "-", 1], 1))})
    bi = lookup(L.BITWISE_LOOKUP, ["dv", "-", 1], 0, 0, 0, mult="m")
    return s, bi, defs


def test_conditional_mult_is_decided_case_by_case():
    s, bi, defs = one_limb_comparator(flag_if_one=False)
    proved = L.prove(s, bi, defs)
    assert proved is not None
    assert set(proved.case.split("|")) == {"mult-zero", "and0"}
    assert proved.verdict.rule == "cond-split"


def test_conditional_mult_with_a_wrong_definition_is_not_proved():
    s, bi, defs = one_limb_comparator(flag_if_one=True)
    assert L.prove(s, bi, defs) is None


# ------------------------------------------------------------ memory (trusted)


def receive(data, mult=("-", 1), aspace=2, ptr="ptr"):
    """A memory interaction [address_space, pointer, data..., timestamp]."""
    m = list(mult) if isinstance(mult, tuple) else mult
    return {"id": L.MEMORY_BUS, "mult": m, "args": [aspace, ptr, *data, "ts"]}


def test_memory_cases_need_a_receive():
    _consts = L._value(solver(["a", "b", "m", "ptr", "ts"]))  # constants only: nothing is known
    assert [c.name for c in L.memory_cases(receive(["a", "b"], mult=P - 1), _consts)] == ["recv-bytes"]
    assert L.memory_cases(receive(["a"], mult=1), _consts) == []  # a send
    assert L.memory_cases(receive(["a"], mult="m"), _consts) == []  # not known to be -1
    (c,) = L.memory_cases(receive(["a", "b"]), _consts)
    assert not c.exact and c.row == (Bounded("a", 255), Bounded("b", 255))


def test_gated_receive_gives_bytes_once_its_flag_is_pinned():
    # mult = -f: the receive is active only where the opcode flag f is 1.
    s = solver(["a", "b", "f"])
    L.assume(s, "r", [], memory=[receive(["a", "b"], mult=["-", "f"])])
    assert s.interval("a") is None  # f unknown: no range
    t = solver(["a", "b", "f"], premises=[["f", "-", 1]])
    L.assume(t, "r", [], memory=[receive(["a", "b"], mult=["-", "f"])])
    assert t.interval("a")[:2] == (0, 255) and t.interval("b")[:2] == (0, 255)
    u = solver(["a", "b", "f"], premises=[["f", "-", 1]])
    L.assume(u, "r", [], memory=[receive(["a", "b"], mult=["-", "f"])], memory_ranges=False)
    assert u.interval("a") is None


def test_a_fact_from_a_lookup_activates_a_receive():
    # The PcLookup's program row pins the flag, which makes the receive active.
    s = solver(["op", "f", "a"], premises=[["f", "-", "op"]])
    L.assume(s, "r", [lookup(L.PC_LOOKUP, 100, "op", mult=1)], program={100: (1,)},
             memory=[receive(["a"], mult=["-", "f"])])
    assert s.interval("a")[:2] == (0, 255)


def test_x0_reads_zero_only_when_trusted():
    consts = L._value(solver(["a", "b", "ts"]))
    x0 = receive(["a", "b"], aspace=L.REGISTER_AS, ptr=0)
    assert [c.name for c in L.memory_cases(x0, consts)] == ["recv-bytes"]
    assert [c.name for c in L.memory_cases(x0, consts, trust_x0=True)] == ["recv-bytes", "x0"]
    # Another register, or x0's pointer in memory (address space 2): bytes only.
    for other in (receive(["a"], aspace=L.REGISTER_AS, ptr=4), receive(["a"], aspace=2, ptr=0)):
        assert [c.name for c in L.memory_cases(other, consts, trust_x0=True)] == ["recv-bytes"]


def test_gated_x0_receive_gives_zero_data():
    # beq against x0: the receive of rs2 = x0 is active once the flag is pinned.
    s = solver(["a", "b", "f"], premises=[["f", "-", 1]])
    L.assume(s, "r", [], memory=[receive(["a", "b"], mult=["-", "f"], aspace=1, ptr=0)],
             trust_x0=True)
    assert s.implies("a").__class__.__name__ == "Implied"
    assert any(":x0:" in t for t in s.implies("b").solved)
    t = solver(["a", "b", "f"], premises=[["f", "-", 1]])
    L.assume(t, "r", [], memory=[receive(["a", "b"], mult=["-", "f"], aspace=1, ptr=0)])
    assert t.implies("a").__class__.__name__ == "Unknown"


def test_a_range_check_on_an_expression_gives_a_named_range():
    # [x + 2y, 3]: no column holds x + 2y, so a fresh name does; rule IB then
    # narrows x and y from it.
    s = solver(["x", "y"], ranges=[("x", 255), ("y", 255)])
    L.assume(s, "r", [lookup(L.VARIABLE_RANGE_CHECKER, ["x", "+", [2, "*", "y"]], 3)])
    assert s.interval("y")[:2] == (0, 3) and s.interval("x")[:2] == (0, 7)
    # Not for a gated lookup while its mult may be 0 (a gated range), nor
    # without lookup ranges.
    t = solver(["x", "y", "m"], ranges=[("x", 255), ("y", 255)])
    L.assume(t, "r", [lookup(L.VARIABLE_RANGE_CHECKER, ["x", "+", "y"], 3, mult="m")])
    assert t.interval("x")[:2] == (0, 255) and t.gated_ranges == 1
    # Once m = 1 is known, the gated range opens (rule GR).
    t.add_premise(["m", "-", 1], "on")
    t.propagate()
    assert t.interval("x")[:2] == (0, 7) and t.gated_ranges_opened == 1
    u = solver(["x", "y"], ranges=[("x", 255), ("y", 255)])
    L.assume(u, "r", [lookup(L.VARIABLE_RANGE_CHECKER, ["x", "+", "y"], 3)], ranges=False)
    assert u.interval("x")[:2] == (0, 255)
