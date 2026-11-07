"""The isolated SMT diagnostic must preserve field and mapping semantics."""

from types import SimpleNamespace

import pytest

from experiments.no_smt.validate_residuals import (
    Unsupported,
    diagnose,
    export_case,
    find_z3,
    is_prime,
    solve_script,
)


def context(premises=(), domains=None, buses=(), solved=None):
    return {
        "premises": [[e, f"reference:c{i}"] for i, e in enumerate(premises)],
        "domains": domains or {},
        "solved": solved or {},
        "reference_buses": list(buses),
        "assumptions": ["explicit-test-model"],
    }


def case(query=None, definitions=None, lookup=None):
    out = {"id": "test-case", "query": query, "definitions": definitions or {}}
    if lookup is not None:
        out["lookup"] = lookup
    return out


@pytest.fixture(scope="module")
def z3_binary():
    try:
        return find_z3()
    except Unsupported:
        pytest.skip("isolated diagnostics require an already installed local Z3 binary")


def check(z3_binary, target, source):
    export = export_case(target, source, p=17)
    result = diagnose(export, z3_binary)
    assert result["source"]["status"] == "sat", result
    assert result["diagnostic_smt_checks"] == 2
    return result


def test_modular_field_wrap_is_not_integer_equality(z3_binary):
    source = context([["x", "+", 1]])
    result = check(z3_binary, case(["x", "-", 16]), source)
    assert result["classification"] == "implied-by-reference-slice"
    result = check(z3_binary, case("x"), source)
    assert result["classification"] == "countermodel-to-reference-slice-only"


def test_candidate_definition_does_not_rewrite_same_named_reference_column(z3_binary):
    source = context([["x", "-", 1], ["y", "-", 2]])
    target = case(["x", "-", 2], {"x": "y"})
    result = check(z3_binary, target, source)
    assert result["classification"] == "implied-by-reference-slice"
    target = case(["x", "-", 1], {"x": "y"})
    result = check(z3_binary, target, source)
    assert result["classification"] == "countermodel-to-reference-slice-only"


def test_candidate_constraints_never_enter_source(z3_binary):
    target = case("x")
    target["constraints"] = ["x"]
    source = context(domains={"x": [0, 2, None, ["source-domain"]]})
    result = check(z3_binary, target, source)
    assert result["classification"] == "countermodel-to-reference-slice-only"


def test_inconsistent_source_is_reported_without_a_vacuous_proof(z3_binary):
    export = export_case(case("x"), context(["x", ["x", "-", 1]]), p=17)
    result = diagnose(export, z3_binary)
    assert result["source"]["status"] == "unsat"
    assert result["negated_goal"] is None
    assert result["classification"] == "inconsistent-reference-slice"
    assert result["diagnostic_smt_checks"] == 1


def quotient(numerator, denominator):
    return {"kind": "Quotient", "opaque": {"QuotientOrZero": [numerator, denominator]}}


def test_total_quotient_zero_branch_is_not_cross_multiplication(z3_binary):
    source = context([["d", "-", 0]])
    definitions = {"q": quotient(1, "d")}
    result = check(z3_binary, case("q", definitions), source)
    assert result["classification"] == "implied-by-reference-slice"
    result = check(z3_binary, case([["q", "*", "d"], "-", 1], definitions), source)
    assert result["classification"] == "countermodel-to-reference-slice-only"


def test_total_quotient_nonzero_branch_uses_field_inverse(z3_binary):
    source = context([["d", "-", 2]])
    result = check(z3_binary, case(["q", "-", 9], {"q": quotient(1, "d")}), source)
    assert result["classification"] == "implied-by-reference-slice"


def test_exact_prime_product_split_and_composite_rejection(z3_binary):
    source = context([["x", "*", ["x", "-", 1]]])
    result = check(z3_binary, case([["x", "*", "x"], "-", "x"]), source)
    assert result["classification"] == "implied-by-reference-slice"
    assert is_prime(2) and is_prime(2_013_265_921)
    for modulus in (0, 1, 15, 561, 2**64, True):
        with pytest.raises(Unsupported, match="prime"):
            export_case(case(0), context(), p=modulus)


def test_disabled_lookup_cannot_supply_a_byte_range(z3_binary):
    row = {"id": 6, "mult": 0, "args": ["x", 0, 0, 0]}
    source = context(domains={"x": [0, 16, None, ["field-window"]]}, buses=[row])
    target = case(lookup={"id": 3, "mult": 1, "args": ["x", 0]})
    result = check(z3_binary, target, source)
    assert result["classification"] == "countermodel-to-reference-slice-only"
    target["lookup"]["mult"] = 0
    assert (
        check(z3_binary, target, source)["classification"]
        == "implied-by-reference-slice"
    )


def test_exact_xor_and_symbolic_width_lookup_semantics(z3_binary):
    source = context(
        [["x", "-", 5], ["y", "-", 3]],
        buses=[{"id": 6, "mult": 1, "args": ["x", "y", "z", 1]}],
    )
    result = diagnose(export_case(case(["z", "-", 6]), source, p=257), z3_binary)
    assert result["classification"] == "implied-by-reference-slice", result
    source = context(
        [["bits", "-", 0]],
        buses=[{"id": 3, "mult": 1, "args": ["x", "bits"]}],
    )
    assert (
        check(z3_binary, case("x"), source)["classification"]
        == "implied-by-reference-slice"
    )


def test_unknown_variable_width_is_not_a_proof_of_valid_table_membership(z3_binary):
    source = context(buses=[{"id": 3, "mult": 1, "args": [0, 26]}])
    target = case(lookup={"id": 3, "mult": 1, "args": [0, 26]})
    result = diagnose(export_case(target, source, p=257), z3_binary)
    assert result["source"]["status"] == "sat", result
    assert result["classification"] == "countermodel-to-reference-slice-only"


@pytest.mark.parametrize("query", [True, [], ["x", "/", 2], ["+", "x"], {"opaque": 1}])
def test_malformed_queries_decline(query):
    with pytest.raises(Unsupported):
        export_case(case(query), context(["x"]), p=17)


@pytest.mark.parametrize(
    "definition",
    [
        {"kind": "Opaque", "opaque": {"Xor": [1, 2]}},
        {"kind": "Quotient", "opaque": {"QuotientOrZero": [1]}},
        {"kind": "Quotient", "opaque": {"Unexpected": [1, 2]}},
        {"kind": "Quotient", "opaque": {"QuotientOrZero": [1, "not-reference"]}},
        ["x", "/", 2],
    ],
)
def test_unsupported_or_malformed_definitions_decline(definition):
    with pytest.raises(Unsupported):
        export_case(case("q", {"q": definition}), context(["x"]), p=17)


def test_bad_domains_and_missing_table_configuration_decline():
    for domain in (
        (-1, 3, None, []),
        (0, 17, None, []),
        (0, 3, [4], []),
        (False, 3, None, []),
    ):
        with pytest.raises(Unsupported):
            export_case(case("x"), context(domains={"x": list(domain)}), p=17)
    with pytest.raises(Unsupported, match="configuration"):
        export_case(case(lookup={"id": 7, "mult": 1, "args": [0, 0]}), context(), p=17)


def test_cone_cap_is_explicit_and_safe_symbol_names_prevent_smt_injection(z3_binary):
    name = "x)\n(assert false) ;"
    source = context([[name, "-", 1], ["y", "-", name]])
    export = export_case(case([name, "-", 1]), source, p=17, max_rows=1)
    assert export.metadata["cone"]["omitted_rows"] == 1
    assert export.metadata["cone"]["hit_row_cap"]
    assert diagnose(export, z3_binary)["classification"] == "implied-by-reference-slice"


def test_solver_error_is_never_interpreted_as_unsat(monkeypatch, z3_binary):
    import experiments.no_smt.validate_residuals as module

    completed = SimpleNamespace(
        returncode=0, stdout='unsat\n(error "bad encoding")\n', stderr=""
    )
    monkeypatch.setattr(module.subprocess, "run", lambda *args, **kwargs: completed)
    result = solve_script(z3_binary, "(check-sat)", 10)
    assert result["status"] == "error"
