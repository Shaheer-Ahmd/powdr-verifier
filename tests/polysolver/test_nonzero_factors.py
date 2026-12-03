"""Rules NZ and NZ': a factor whose interval holds no multiple of p is nonzero, so the others' product is 0.

NZ answers a query from a premise once its nonzero factors are dropped; NZ'
puts those factors into the nonzero index and proposes what the rest says,
as an equation that NZ checks (or narrows a domain, for one variable).
"""

import random

import pytest

from src.polysolver import BABYBEAR, Implied, PolySolver, Quotient, Unknown, VarTable
from src.polysolver import poly

from .test_spec import add, mul, sub

P = BABYBEAR
INV256 = pow(256, P - 2, P)


def solver(names, premises, ranges, p=P, **kw):
    kw.setdefault("max_terms", min(64, p - 1))
    s = PolySolver(VarTable(), declared=names, p=p, **kw)
    for tag, e in premises:
        s.add_premise(e, tag)
    for x, lo, hi in ranges:
        s.add_range(x, lo, hi, f"range:{x}")
    s.propagate()
    return s


def comparison(**kw):
    """(a - f) * (f + 256 - a) = 0 with a and f bytes: a less-than gadget's shape."""
    premise = mul(sub("a", "f"), sub(add("f", 256), "a"))
    return solver(["a", "f"], [("cmp", premise)], [("a", 0, 255), ("f", 0, 255)], **kw)


def test_propagate_defers_replacements():
    # f + 256 - a lies in [1, 511]: never 0, so a = f. propagate() puts the
    # factor into the index, and rule NZ answers a - f from the premise; but
    # nothing is replaced: NZ''s equation waits for add_solved_all.
    s = comparison()
    assert not s._solved and s.nonzero_facts == 1 and s.nonzero_factor_equations == 0
    v = s.implies(sub("a", "f"))
    assert isinstance(v, Implied) and v.rule == "nonzero-factor"
    assert {"cmp", "range:a", "range:f"} <= set(v.premises)
    assert not any(p.basis for p in s._premises)  # no derived premise


def test_an_empty_batch_lets_nz_prime_propose():
    # add_solved_all([]): no caller equation, so NZ' proposes f = a (the last
    # name of the tie), NZ proves it, and f is replaced by a.
    s = comparison()
    assert s.add_solved_all([]) == []
    assert s._solved.get(s.table.var("f")) == {((s.table.var("a"), 1),): 1}
    v = s.implies(sub("a", "f"))
    assert isinstance(v, Implied) and v.rule == "trivial"
    assert {"cmp", "cmp:nz': f", "range:a", "range:f"} <= set(v.solved)
    assert s.nonzero_factor_equations == 1
    assert s.solved_accepted == 0 and s.solved_log == []


def test_a_caller_hint_gets_the_first_choice():
    # NZ' would replace f by a. The caller's a = f is checked first (rule NZ
    # proves it), so a is replaced by f, and NZ''s candidate is then stale.
    s = comparison()
    (v,) = s.add_solved_all([("a", "f", "hint:a")])
    assert isinstance(v, Implied) and v.rule == "nonzero-factor"
    var = s.table.var
    assert s._solved == {var("a"): {((var("f"), 1),): 1}}
    assert s.solved_log[-1] == ("hint:a", v, False)  # replaced, not merely agreeing
    assert s.nonzero_factor_equations == 0


def test_rule_nz_answers_a_query_nz_prime_cannot_propose():
    # z*w has no pivot (no variable occurs alone), so NZ' stores nothing for
    # it; the query rule NZ proves z*w = 0 from the premise directly.
    premise = mul("z", "w", sub(add("f", 256), "a"))
    s = solver(["a", "f", "z", "w"], [("p", premise)], [("a", 0, 255), ("f", 0, 255)])
    s.add_solved_all([])  # NZ''s turn: the candidate has no pivot
    assert s.nonzero_factor_unproposable == 1 and s.nonzero_factor_equations == 0
    v = s.implies(mul(3, "z", "w"))
    assert isinstance(v, Implied) and v.rule == "nonzero-factor"
    # The factor is read from the nonzero index NZ' filled: its ranges are named by their tags.
    assert {"p", "range:a", "range:f"} <= set(v.premises)
    assert isinstance(s.implies("z"), Unknown)  # only the product is 0


def test_the_nonzero_factor_goes_into_the_index():
    # g = a / (f + 256 - a): with the factor in the nonzero index, rule U
    # proves g * (f + 256 - a) = a without a split. (Only propagate() runs,
    # and z*w has no pivot anyway: f is not replaced, and the denominator
    # stays f + 256 - a.)
    premise = mul("z", "w", sub(add("f", 256), "a"))
    names = ["a", "f", "z", "w"]
    ranges = [("a", 0, 255), ("f", 0, 255)]
    s = solver(names, [("p", premise)], ranges)
    d = sub(add("f", 256), "a")
    defs = s.make_defs({"g": Quotient("a", d)})
    v = s.implies(sub(mul("g", d), "a"), defs)
    assert isinstance(v, Implied) and v.rule == "unit-cancel"
    assert {"range:a", "range:f"} <= set(v.premises)
    assert s.forks == 0
    # Without the rules the same query needs a split, and the d = 0 case fails.
    off = solver(names, [("p", premise)], ranges, nonzero_factors=False)
    assert isinstance(off.implies(sub(mul("g", d), "a"), off.make_defs({"g": Quotient("a", d)})), Unknown)


def test_one_variable_left_narrows_its_domain():
    # x(x - 1)(f + 256 - a) = 0: the kept product is in x alone, so NZ'
    # narrows x to {0, 1}, as rule D would read x(x - 1).
    premise = mul("x", sub("x", 1), sub(add("f", 256), "a"))
    s = solver(["a", "f", "x"], [("p", premise)], [("a", 0, 255), ("f", 0, 255)])
    d = s._domains[s.table.var("x")]
    assert d.values == frozenset({0, 1}) and "p" in d.tags
    assert s.nonzero_factor_domains == 1 and s.nonzero_factor_equations == 0


def test_two_carries_make_a_merge_provable():
    # Two pointers from the same base: p_k = r0 + 256 r1 - 65536 c_k with
    # each carry c_k in {0, 1}, written c_k (c_k - 1) = 0. With p_k in
    # [0, 65535], c_k - 1 is nonzero, so c_k = 0. NZ' proposes p1 = r0 + 256 r1
    # (the smallest coefficients), and then the merge p4 = p1 reads as c4 = 0.
    inv = pow(65536, P - 2, P)

    def carry(p):
        return mul(inv, sub(add("r0", mul(256, "r1")), p))

    names = ["p1", "p4", "r0", "r1"]
    premises = [(f"c{k}", mul(carry(f"p{k}"), sub(carry(f"p{k}"), 1))) for k in (1, 4)]
    ranges = [("p1", 0, 65535), ("p4", 0, 65535), ("r0", 0, 255), ("r1", 0, 255)]
    s = solver(names, premises, ranges)
    assert isinstance(s.add_solved("p4", "p1", "merge"), Implied)
    off = solver(names, premises, ranges, nonzero_factors=False)
    assert isinstance(off.add_solved("p4", "p1", "merge"), Unknown)


def test_a_waiting_hint_succeeds_after_one_proposal():
    # The merge p4 = p1 of test_two_carries_make_a_merge_provable, followed:
    # checked first, it is rejected (two premises would have to combine);
    # NZ' then proposes p1 = r0 + 256 r1 (lossless: its interval is p1's
    # range), which wakes the merge, and on its second check it holds.
    inv = pow(65536, P - 2, P)

    def carry(p):
        return mul(inv, sub(add("r0", mul(256, "r1")), p))

    premises = [(f"c{k}", mul(carry(f"p{k}"), sub(carry(f"p{k}"), 1))) for k in (1, 4)]
    ranges = [("p1", 0, 65535), ("p4", 0, 65535), ("r0", 0, 255), ("r1", 0, 255)]
    s = solver(["p1", "p4", "r0", "r1"], premises, ranges)
    (v,) = s.add_solved_all([("p4", "p1", "merge")])
    assert isinstance(v, Implied)
    assert s.nonzero_factor_equations == 1 and s.solved_on_retry == 1
    var = s.table.var
    assert s._solved[var("p1")] == {((var("r0"), 1),): 1, ((var("r1"), 1),): 256}
    assert s._solved_tag[var("p1")][0] == "c1:nz': p1"


def test_nz_checks_what_nz_prime_proposes_over_the_term_cap():
    # (z - a) * (u + v + w) expands to six terms, over a five-term cap, so the
    # premise has no key as a whole. NZ' reads it factor by factor, and so does
    # NZ: z - a = 0 is proved before any batch, and NZ''s proposal z = a is
    # accepted at its first check.
    premises = [("product", mul(sub("z", "a"), add("u", "v", "w")))]
    s = solver(["a", "u", "v", "w", "z"], premises, [(x, 1, 2) for x in "uvw"], max_terms=5)
    v = s.implies(sub("z", "a"))
    assert isinstance(v, Implied) and v.rule == "nonzero-factor"
    assert s.add_solved_all([]) == []
    var = s.table.var
    assert s._solved.get(var("z")) == {((var("a"), 1),): 1}
    assert s.nonzero_factor_equations == 1 and s.nonzero_factor_rejected == 0


def test_a_rejected_rule_proposal_leaves_the_batch_and_starts_no_case_split(monkeypatch):
    # NZ' never proposes what NZ cannot check (the test above), so this one
    # makes NZ decline. z has three values, and z + g = 2, z^2 + g = 4 allow
    # only z = 2: a caller's equation about z that failed would start rule C.
    # NZ''s rejected z = a does not: it is not retried, and C does not run.
    # Once the premise is read again (b's range narrows), it is proposed again,
    # read afresh, and accepted.
    premises = [(f"{x}-set", mul(x, sub(x, 1), sub(x, 2))) for x in ("z", "g")]
    premises += [
        ("product", mul(sub("z", "a"), sub(add("f", 256), "b"))),
        ("sum", sub(add("z", "g"), 2)),
        ("square", sub(add(mul("z", "z"), "g"), 4)),
    ]
    s = solver(["a", "b", "f", "g", "z"], premises, [("b", 0, 255), ("f", 0, 255)])
    monkeypatch.setattr(s, "_rule_nz", lambda k: Unknown("declined for the test"))
    assert s.add_solved_all([]) == []
    assert s.nonzero_factor_rejected == 1 and s.nonzero_factor_equations == 0
    assert s.case_splits == 0 and s.solved_rechecks == 0 and not s._solved
    monkeypatch.undo()
    s.add_range("b", 0, 100, "narrower")  # the product is read again
    assert s.add_solved_all([]) == []
    var = s.table.var
    assert s._solved.get(var("z")) == {((var("a"), 1),): 1}
    assert s.nonzero_factor_equations == 1 and s.case_splits == 0
    assert s.solved_log == []


@pytest.mark.parametrize("two_limb_first", [True, False])
def test_a_proposal_that_keeps_ranges_goes_first(two_limb_first):
    # An adder b = a (c = 0) over two byte limbs. Carry 0 is (b0 - a0) / 256,
    # carry 1 is (b0 + 256 b1 - a0 - 256 a1) / 65536; each is 0 or 1, and
    # each "carry - 1" is nonzero by its interval, so both carries are 0.
    # Carry 1's only pivots lose b0's (or a0's) byte range to a fresh name;
    # carry 0's pivot b0 = a0 keeps it (rule RT moves it). Whatever the order
    # of the premises, b0 = a0 goes first, and carry 1 then reads
    # 256 (a1 - b1): b1 = a1.
    inv256, inv65536 = pow(256, P - 2, P), pow(65536, P - 2, P)
    c0 = mul(inv256, sub("b0", "a0"))
    c1 = mul(inv65536, sub(add("b0", mul(256, "b1")), add("a0", mul(256, "a1"))))
    premises = [("carry0", mul(c0, sub(c0, 1))), ("carry1", mul(c1, sub(c1, 1)))]
    if two_limb_first:
        premises.reverse()
    s = solver(["a0", "a1", "b0", "b1"], premises, [(x, 0, 255) for x in ("a0", "a1", "b0", "b1")])
    s.add_solved_all([])  # NZ''s turn
    var = s.table.var
    assert s._solved.get(var("b0")) == {((var("a0"), 1),): 1}
    assert s._solved.get(var("b1")) == {((var("a1"), 1),): 1}
    assert s.nonzero_factor_equations == 2 and s.nonzero_factor_lossy == 0
    assert isinstance(s.add_solved("b0", "a0", "hint"), Implied)


def test_an_equation_that_reads_x_equals_x_is_accepted():
    # NZ' replaced f by a (an empty batch); a caller's a = f, in a later
    # batch, now reads a = a. It holds, and there is nothing to replace:
    # accepted, as agreeing.
    s = comparison()
    s.add_solved_all([])
    agreed = s.solved_agreed
    v = s.add_solved("a", "f", "hint")
    assert isinstance(v, Implied) and s.solved_agreed == agreed + 1


def test_a_lossy_proposal_is_the_last_resort_and_proves_a_selector():
    # Booleans x, y, z with (x + y + z - 1) * (f + 256 - a) = 0, a and f bytes:
    # exactly one of x, y, z is 1, but no premise says so on its own. The
    # selector 2x + 2y + 4z = 4 then gives z = 1, yet alone (and to rule QC,
    # which reads only premises over finite sets) it also allows (1, 1, 0).
    # NZ''s only candidates are lossy (z = 1 - x - y over [-1, 1] is wider
    # than z's {0, 1}). Proposed as the last resort, z's set goes onto a
    # fresh name r = 1 - x - y; rule O reads r + x + y = 1 as a group, and
    # the selector, now -2x - 2y = 0, pins x = y = 0: z = 1.
    names = ["a", "f", "x", "y", "z"]
    premises = [(f"bool:{v}", mul(v, sub(v, 1))) for v in "xyz"]
    premises += [("one", mul(sub(add("x", "y", "z"), 1), sub(add("f", 256), "a"))),
                 ("selector", sub(add(mul(2, "x"), mul(2, "y"), mul(4, "z")), 4))]
    s = solver(names, premises, [("a", 0, 255), ("f", 0, 255)])
    assert isinstance(s.implies(sub("z", 1)), Unknown)
    s.add_solved_all([])
    assert s.nonzero_factor_lossy == 1
    assert isinstance(s.implies(sub("z", 1)), Implied)


def test_a_scaled_reading():
    # An adder's carry c = (a - b) / 256 is 0 or 1: c * (c - 1) = 0. Times
    # 256, c - 1 reads a - b - 256, in [-511, -1]: so c = 0, and a = b.
    c = mul(INV256, sub("a", "b"))
    s = solver(["a", "b"], [("carry", mul(c, sub(c, 1)))], [("a", 0, 255), ("b", 0, 255)])
    assert isinstance(s.implies(sub("a", "b")), Implied)


def test_an_interval_that_holds_p_is_not_enough():
    # x + 1 with x anywhere in [0, p - 1] lies in [1, p]: p is in there
    # (x = p - 1 makes it 0), so nothing follows for y.
    s = solver(["x", "y"], [("p", mul(add("x", 1), "y"))], [("x", 0, P - 1)])
    assert isinstance(s.implies("y"), Unknown)
    assert s.nonzero_facts == 0


def test_a_wide_interval_without_a_multiple_of_p():
    # x + y + 1 with x, y in [0, (p - 3) / 2] lies in [1, p - 2]: wider than
    # rule IB allows, but it holds no multiple of p.
    half = (P - 3) // 2
    s = solver(["x", "y", "z"], [("p", mul("z", add("x", "y", 1)))], [("x", 0, half), ("y", 0, half)])
    assert isinstance(s.implies("z"), Implied)


def test_a_factor_over_solved_variables():
    # w = f + 256 - a is solved first; the premise (a - f) * w reads the
    # same as the comparison under it, and the verdict names the solved equation.
    premises = [("cmp", mul(sub("a", "f"), "w")), ("wdef", sub("w", sub(add("f", 256), "a")))]
    # IB off: its open end would range w from wdef (w in [1, 511]) before w is solved.
    s = solver(["a", "f", "w"], premises, [("a", 0, 255), ("f", 0, 255)], integer_bounds=False)
    assert isinstance(s.implies(sub("a", "f")), Unknown)  # w has no range
    assert isinstance(s.add_solved("w", sub(add("f", 256), "a"), "w:def"), Implied)
    v = s.implies(sub("a", "f"))
    assert isinstance(v, Implied) and "w:def" in set(v.premises) | set(v.solved)


def test_contradiction_is_not_used():
    # (x + 1) * (y + 1) with x, y bytes: both factors are nonzero, so there
    # is no model. Counted; nothing is proposed.
    s = solver(["x", "y"], [("p", mul(add("x", 1), add("y", 1)))], [("x", 0, 255), ("y", 0, 255)])
    assert s.nonzero_factor_contradictions == 1 and s.nonzero_factor_equations == 0
    assert not s._solved


def test_switch():
    s = comparison(nonzero_factors=False)
    assert isinstance(s.implies(sub("a", "f")), Unknown)
    assert s.nonzero_factor_equations == 0 and not s._nonzero and not s._solved


# Forks have no public entry point (rules Q and I make them), so these two
# call _assuming directly: the two ways a fork enters the solver.


def _fork_parent():
    premise = mul(sub("a", "f"), sub(add("f", 256), "a"))
    ranges = [(x, 0, 255) for x in ("a", "f", "u", "v")]
    return solver(["a", "f", "u", "v"], [("cmp", premise)], ranges)


def test_an_ordinary_fork_defers_nz_prime_equations():
    # A fork for an assumption that is not a sum of squares only propagates
    # (_settle), as propagate() does: NZ''s candidate f = a waits, nothing is
    # replaced, and rule NZ answers a - f from the premise.
    s = _fork_parent()
    seeds = {s.table.var(x) for x in ("a", "f", "u")}
    fork = s._assuming(poly.expand(sub("u", 3), s._plain, s.p, s.max_terms), seeds, "u != 3",
                       nonzero=True)
    assert not fork._solved
    v = fork.implies(sub("a", "f"))
    assert isinstance(v, Implied) and v.rule == "nonzero-factor"


def test_a_sum_of_squares_fork_lets_nz_prime_propose_after_its_equations():
    # A fork for (u - v)^2 = 0 submits u = v (read off the square) through
    # add_solved_all, and NZ' proposes there too, after it: in the fork, f is
    # replaced by a. The parent is untouched.
    s = _fork_parent()
    seeds = {s.table.var(x) for x in ("a", "f", "u", "v")}
    square = poly.expand(mul(sub("u", "v"), sub("u", "v")), s._plain, s.p, s.max_terms)
    fork = s._assuming(square, seeds, "(u - v)^2 = 0")
    var = s.table.var
    assert var("v") in fork._solved or var("u") in fork._solved  # the square's equation
    assert fork._solved.get(var("f")) == {((var("a"), 1),): 1}  # NZ''s, after it
    assert not s._solved


@pytest.mark.parametrize("seed", range(100))
def test_sound_on_a_small_field(seed):
    # Over F_101: random products of affine factors over ranged x, y, z.
    # Every derived premise and every accepted equation holds, and every
    # entry of the nonzero index is nonzero, in every model; every model
    # stays inside the domains. One
    # factor of each premise vanishes at a random point of the ranges, so
    # there are models to check.
    p = 101
    rng = random.Random(seed)
    names = ["x", "y", "z"]
    ranges = {}
    for x in names:
        lo = rng.randrange(0, p)
        ranges[x] = (lo, min(p - 1, lo + rng.choice([1, 3, 10, 30])))
    point = {x: rng.randint(lo, hi) for x, (lo, hi) in ranges.items()}

    def factor():
        vs = rng.sample(names, rng.choice([1, 2]))
        return {x: rng.randrange(1, p) for x in vs}, rng.randrange(0, p)

    def vanishing(w):
        return w, -sum(c * point[x] for x, c in w.items()) % p

    premises = []
    for _ in range(rng.choice([1, 2])):
        fs = [factor() for _ in range(rng.choice([2, 3]))]
        j = rng.randrange(len(fs))
        fs[j] = vanishing(fs[j][0])
        premises.append(fs)

    def expr(w, c0):
        return add(c0, *(mul(c, x) for x, c in w.items()))

    def value(w, c0, m):
        return (c0 + sum(c * m[x] for x, c in w.items())) % p

    s = solver(names, [(f"p{i}", mul(*(expr(*f) for f in fs))) for i, fs in enumerate(premises)],
               [(x, lo, hi) for x, (lo, hi) in ranges.items()], p=p)
    s.add_solved_all([])  # NZ''s turn: its equations are checked below too
    models = [
        m
        for m in (
            {"x": a, "y": b, "z": c}
            for a in range(ranges["x"][0], ranges["x"][1] + 1)
            for b in range(ranges["y"][0], ranges["y"][1] + 1)
            for c in range(ranges["z"][0], ranges["z"][1] + 1)
        )
        if all(_product(fs, m, value, p) == 0 for fs in premises)
    ]
    assert point in models
    for prem in s._premises:
        if prem.basis:  # derived by a rule
            for m in models:
                assert _eval(prem.expr, m, p) == 0, (prem.expr, m, premises, ranges)
    # Fresh names (RT's #carried:x) are names for their definitions: every
    # model extends by them, in the order they were made.
    for prem in s._premises:
        e = prem.expr
        if isinstance(e, list) and isinstance(e[0], str) and e[0].startswith("#") and e[1] == "-":
            for m in models:
                m[e[0]] = _eval(e[2], m, p)
    for v, t in s._solved.items():  # NZ''s equations and the pins
        for m in models:
            got = sum(c * _monomial(s, mono, m) for mono, c in t.items()) % p
            assert m[s.table.name(v)] == got, (s.table.name(v), t, m, premises, ranges)
    for e, *_ in s._nonzero:
        for m in models:
            got = sum(c * _monomial(s, mono, m) for mono, c in e.items()) % p
            assert got != 0, (e, m, premises, ranges)
    for x in names:
        d = s._domains[s.table.var(x)]
        assert all(d.lo <= m[x] <= d.hi for m in models), (x, d[:2], premises, ranges)
    # Every query rule NZ (or any rule) proves holds in every model: each
    # factor, each product of two factors of a premise, and random affine forms.
    queries = [expr(*f) for fs in premises for f in fs]
    queries += [mul(expr(*f), expr(*g)) for fs in premises for f in fs for g in fs if f is not g]
    queries += [expr(*factor()) for _ in range(4)]
    for q in queries:
        if isinstance(s.implies(q), Implied):
            assert all(_eval(q, m, p) == 0 for m in models), (q, premises, ranges)


def _product(fs, m, value, p):
    out = 1
    for f in fs:
        out = out * value(*f, m) % p
    return out


def _eval(e, m, p):
    if isinstance(e, int):
        return e % p
    if isinstance(e, str):
        return m[e]
    a, op, b = e
    a, b = _eval(a, m, p), _eval(b, m, p)
    return {"+": a + b, "-": a - b, "*": a * b}[op] % p


def _monomial(s, mono, env):
    out = 1
    for v, e in mono:
        out *= env[s.table.name(v)] ** e
    return out
