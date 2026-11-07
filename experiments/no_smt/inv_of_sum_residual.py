"""Explain the three residual inverse-of-sum obligations without SMT.

This constructs a countermodel to each *local algebraic and byte-range
fragment*, not to the optimizer pass. The active guarded lookup rejects it.
A further algebraic rule cannot recover that missing conditional table fact.
Run from the experimental checkout:
    PYTHONPATH=. python experiments/no_smt/inv_of_sum_residual.py
"""

from src.polysolver import BABYBEAR, variables
from src.redesign.circuit import load_step
from src.redesign.tables import is_row


def evaluate(e, model):
    if isinstance(e, int):
        return e % BABYBEAR
    if isinstance(e, str):
        return model[e]
    if len(e) == 2:
        return -evaluate(e[1], model) % BABYBEAR
    left, op, right = e
    a, b = evaluate(left, model), evaluate(right, model)
    return {"+": a + b, "-": a - b, "*": a * b}[op] % BABYBEAR


for block in ("2104736", "2106368"):
    before = load_step("keccak", block, "008")
    after = load_step("keccak", block, "009")
    for target in after.constraints:
        inverse = next(
            (n for n in variables(target) if n.startswith("inv_of_sum")), None
        )
        if inverse is None:
            continue
        cmp = next(n for n in variables(target) if n.startswith("cmp_result"))
        instance = cmp.split("@")[0].removeprefix("cmp_result_")
        recipe = after.derived[inverse][0]["QuotientOrZero"]
        denominator = recipe[1]
        limbs = sorted(variables(denominator))
        markers = sorted(
            n
            for n in before.columns
            if n.startswith("diff_marker__")
            and n.split("@")[0].endswith("_" + instance)
        )
        difference = next(
            n for n in before.columns if n.split("@")[0] == "diff_val_" + instance
        )
        model = dict.fromkeys(limbs + markers, 0)
        model.update({cmp: 1, difference: BABYBEAR - 1, limbs[-1]: 1, markers[-1]: 1})
        fragment = [
            c
            for c in before.constraints
            if variables(c) and variables(c) <= model.keys()
        ]
        assert all(evaluate(c, model) == 0 for c in fragment)
        assert all(0 <= model[n] <= 255 for n in limbs)
        total = evaluate(denominator, model)
        model[inverse] = pow(total, -1, BABYBEAR) if total else 0
        assert evaluate(target, model) != 0
        lookup = next(
            bi
            for bi in before.stateless
            if difference in set().union(*(variables(e) for e in bi["args"]))
        )
        assert evaluate(lookup["mult"], model) != 0
        args = [evaluate(e, model) for e in lookup["args"]]
        assert is_row(lookup["id"], args) is False
        print(
            block,
            inverse,
            f"{len(fragment)} local algebraic premises hold; byte ranges hold",
        )
        print("  cmp=1, top marker=1, top byte=1, diff_val=p-1, other markers/bytes=0")
        print(
            "  quotient target is",
            evaluate(target, model),
            "; active lookup rejects",
            args,
        )
