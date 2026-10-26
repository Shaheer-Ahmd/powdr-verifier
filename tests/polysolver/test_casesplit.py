"""Rule C: x = v because every case of x's finite-domain group that fits has x = v."""
from functools import reduce

from src.polysolver import BABYBEAR, Implied, PolySolver, Unknown, VarTable

P = BABYBEAR
HALF = (P + 1) // 2  # 1/2 in F_p


def add(*es):
    return reduce(lambda a, b: [a, "+", b], es)


def mul(*es):
    return reduce(lambda a, b: [a, "*", b], es)


def sub(a, b):
    return [a, "-", b]


def ternary(x):
    """x * ((x - 1) * (x - 2)), nested as OpenVM writes it."""
    return [x, "*", [sub(x, 1), "*", sub(x, 2)]]


def solver(names, premises):
    s = PolySolver(VarTable(), declared=names)
    for tag, e in premises.items():
        s.add_premise(e, tag=tag)
    return s


def domain(s, x):
    d = s._domain(s.table.var(x))
    return d and d[0]


def toy(f="f", g="g", extra=None, names=()):
    """Two ternary flags with f + g = 2 and f^2 + g = 4: only f = 2, g = 0 fits."""
    return solver([f, g, "w", "r", *names], {
        f"t_{f}": ternary(f),
        f"t_{g}": ternary(g),
        f"sum_{f}": sub(add(f, g), 2),
        f"dec_{f}": sub(add(mul(f, f), g), 4),
        **(extra or {}),
    })


# ---------------------------------------------------------------- domains


def test_domain_from_factors_in_any_nesting():
    left = mul("f", sub("f", 1), sub("f", 2))  # (f*(f-1))*(f-2)
    for e in (ternary("f"), left):
        assert domain(solver(["f"], {"t": e}), "f") == (0, 1, 2)


def test_domain_with_a_scaled_factor():
    s = solver(["x"], {"t": mul("x", sub(mul(2, "x"), 1))})
    assert domain(s, "x") == (0, HALF)


def tern(t):
    """OpenVM's assert_tern(t): t * (t - 1) * (t - 2) = 0."""
    return mul(t, sub(t, 1), sub(t, 2))


def test_assert_tern_domain_needs_the_solved_columns():
    # mem_as + 2*is_load - 2*is_valid is 0, 1 or 2. Only once mem_as = 2 and
    # is_valid = 1 is that about is_load alone: 2*is_load in {0, 1, 2}.
    t = sub(add("mem_as", mul(2, "is_load")), mul(2, "is_valid"))
    s = solver(["mem_as", "is_load", "is_valid"], {
        "tern": tern(t), "as": sub("mem_as", 2), "valid": sub(1, "is_valid"),
    })
    assert domain(s, "is_load") is None
    for x, v in [("mem_as", 2), ("is_valid", 1)]:
        assert isinstance(s.add_solved(x, v, tag=f"h:{x}"), Implied)
    assert domain(s, "is_load") == (0, 1, HALF)


def test_gated_domain_appears_once_the_gate_is_solved():
    s = solver(["g", "x"], {"gx": mul("g", "x", sub("x", 1)), "g": sub("g", 1)})
    assert domain(s, "x") is None  # remembered as "no domain"...
    assert isinstance(s.add_solved("g", 1, tag="h:g"), Implied)
    assert domain(s, "x") == (0, 1)  # ...until something is added


def test_new_premise_can_give_a_domain():
    s = solver(["x", "y"], {"xy": sub("x", "y")})
    assert domain(s, "x") is None
    s.add_premise(mul("x", sub("x", 1)), tag="b")
    assert domain(s, "x") == (0, 1)


def test_factor_that_becomes_zero_gives_no_domain():
    s = solver(["g", "x"], {"gx": mul(sub("g", 1), "x", sub("x", 1)), "g": sub("g", 1)})
    assert isinstance(s.add_solved("g", 1, tag="h:g"), Implied)
    assert domain(s, "x") is None


def test_expanded_premise_gives_no_domain():
    # x*x - x says x is 0 or 1, but it is not written as a product of linear
    # factors. Not used (sound; costs completeness only).
    assert domain(solver(["x"], {"b": sub(mul("x", "x"), "x")}), "x") is None


# ---------------------------------------------------------------- the rule


def test_toy_proves_both_flags():
    s = toy()
    v = s.implies(sub("f", 2))
    assert v.rule == "case-split"
    # The domain premise of every group variable, then the coupling premises.
    assert sorted(v.premises[:2]) == ["t_f", "t_g"]
    assert sorted(v.premises[2:]) == ["dec_f", "sum_f"]
    assert s.implies("g").rule == "case-split"


def test_wrong_values():
    s = toy()
    v = s.implies(sub("f", 1))
    assert isinstance(v, Unknown) and "C: f can be 2" in v.note
    v = s.implies(sub("f", 5))
    assert isinstance(v, Unknown) and "C: f cannot be 5" in v.note


def test_domain_of_one_value():
    s = solver(["x"], {"sq": mul(sub("x", 3), sub("x", 3))})
    v = s.implies(sub("x", 3))
    assert v.rule == "case-split" and v.premises == ("sq",)


def test_declines():
    s = solver(["x", "y"], {"xy": sub("x", "y")})
    assert "C: no finite domain for x" in s.implies(sub("x", 1)).note
    s = solver(["f"], {"t": ternary("f")})
    assert "C: nothing restricts f further" in s.implies(sub("f", 2)).note
    s = solver(["f", "g"], {"tf": ternary("f"), "tg": ternary("g"), "s": sub(add("f", "g"), 2)})
    assert "C: f can be" in s.implies(sub("f", 2)).note


def test_contradiction_is_not_used():
    # f + g = 2 and f - g = 1 make f = 3/2, which is not a value of f.
    s = solver(["f", "g"], {
        "tf": ternary("f"), "tg": ternary("g"),
        "s": sub(add("f", "g"), 2), "d": sub(sub("f", "g"), 1),
    })
    v = s.implies(sub("f", 2))
    assert isinstance(v, Unknown) and "contradict" in v.note


def test_group_over_the_cap():
    xs = [f"x{i}" for i in range(8)]  # 3^8 = 6561 cases
    s = solver(xs, {**{f"t{x}": ternary(x) for x in xs}, "s": sub(add(*xs), 16)})
    v = s.implies(sub("x0", 2))
    assert isinstance(v, Unknown) and v.kind == "case-split-cap"


def test_premise_with_a_column_without_domain_is_skipped():
    s = toy(extra={"data": mul("f", sub("w", "r"))})
    assert s.implies(sub("f", 2)).rule == "case-split"


def test_query_visits_only_its_own_group():
    # Two instances, as in one step with two load/store instructions. The
    # second has another decoder: f2 * g2 = 1, so f2 = g2 = 1.
    alone = toy()
    assert alone.implies(sub("f", 2)).rule == "case-split"
    s = toy(extra={
        "t_f2": ternary("f2"), "t_g2": ternary("g2"),
        "sum_f2": sub(add("f2", "g2"), 2), "dec_f2": sub(mul("f2", "g2"), 1),
    }, names=["f2", "g2"])
    assert s.implies(sub("f", 2)).rule == "case-split"
    assert s.case_split_nodes == alone.case_split_nodes  # f2, g2 never tried
    assert s.implies(sub("f2", 1)).rule == "case-split"


def test_cases_rule_o_declines():
    # A ternary flag next to a boolean one.
    s = solver(["f", "g"], {
        "tf": ternary("f"), "bg": mul("g", sub("g", 1)),
        "sum": sub(add("f", "g"), 1), "sel": sub("g", 1),
    })
    assert s.implies("f").rule == "case-split"
    # A sum with a non-unit coefficient.
    s = solver(["a", "b"], {
        "ba": mul("a", sub("a", 1)), "bb": mul("b", sub("b", 1)),
        "sum": sub(add("a", mul(2, "b")), 1),
    })
    assert s.implies(sub("a", 1)).rule == "case-split"
    assert s.implies("b").rule == "case-split"
    # Two flags on: the selector still says which.
    flags, weights = ["add", "sub", "xor", "or", "and"], [0, 1, 2, 3, 4]
    s = solver(flags, {
        **{f"b_{x}": mul(x, sub(x, 1)) for x in flags},
        "sum": sub(add(*flags), 2),
        "sel": sub(add(*[mul(w, x) for x, w in zip(flags, weights)]), 2),
    })
    assert s.implies(sub("xor", 1)).rule == "case-split"
    assert s.implies(sub("add", 1)).rule == "case-split"


# ---------------------------------------------------------------- load/store

FLAGS = ["f0", "f1", "f2", "f3"]


def selectors():
    """One per opcode variant: a flag at 2 (f(f-1)/2), or two flags at 1 (fi*fj)."""
    out = [mul(f, sub(f, 1), HALF) for f in FLAGS]
    return out + [mul(a, b) for i, a in enumerate(FLAGS) for b in FLAGS[i + 1:]]


def load_store(code=1, loads=(0, 4)):
    """The chip's 9 premises (variant k has code k + 1), plus data gated by f0."""
    total = add(*FLAGS)
    sel = selectors()
    t = sub(add("mem_as", mul(2, "is_load")), mul(2, "is_valid"))
    return solver([*FLAGS, "is_load", "is_valid", "mem_as", "w", "r"], {
        **{f"t_{f}": ternary(f) for f in FLAGS},
        "sum": mul(total, sub(total, 1), sub(total, 2)),
        "gate": mul(sub(total, 1), sub(total, 2), "is_valid"),
        "opcode": sub(add(*[mul(k + 1, e) for k, e in enumerate(sel)]), code),
        "load": sub("is_load", add(*[sel[k] for k in loads])),
        "tern": tern(t),
        "as": sub("mem_as", 2),
        "valid": sub(1, "is_valid"),
        "data": mul(sub("f0", 1), sub("w", "r")),
    })


def test_load_store_hints_in_powdr_order():
    s = load_store()
    hints = [("mem_as", 2), ("is_valid", 1), ("f0", 2), ("f1", 0), ("f2", 0),
             ("f3", 0), ("is_load", 1), ("w", "r")]
    rules = [s.add_solved(x, t, tag=f"h:{x}").rule for x, t in hints]
    assert s.solved_rejected == 0
    assert rules[2] == "case-split"  # f0 = 2 needs all four flag premises
    assert rules[-1] == "normalize"  # f0 = 2 turned the data premise into w - r


def test_is_load_first_is_proved_too():
    s = load_store()
    for x, v in [("mem_as", 2), ("is_valid", 1)]:
        s.add_solved(x, v, tag=f"h:{x}")
    v = s.implies(sub("is_load", 1))
    assert v.rule == "case-split"
    assert {"h:mem_as", "h:is_valid"} <= set(v.solved)  # the domain of is_load
    # is_load is still tried last, after the flag premises have dropped all
    # but one flag combination. Each of the two searches (is_load != 1, then
    # is_load = 1) walks the 3 + 9 + 27 + 81 = 120 flag values at most, then
    # tries is_load: 122 + 121 = 243. With is_load first it could be 363.
    assert s.case_split_nodes <= 243
