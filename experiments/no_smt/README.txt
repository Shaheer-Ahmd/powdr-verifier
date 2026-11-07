No-SMT verifier experiment

Branch: experiment/no-smt-overnight-2026-11-07
Checkout: /Users/shaheer/powdr-verifier/verifier-no-smt-overnight
Baseline: 8333e6c, in a separate detached checkout.
The original verifier checkout remains on polysolver/rules-interface at 8333e6c.

Final guarded result (see RESULTS.json for every newly discharged instance):
  Default PC policy:           1,969 -> 2,203 / 2,451  (+234; zero regressions)
  Explicit independent ELF:   2,030 -> 2,264 / 2,451  (+234; zero regressions)
  SMT calls / forbidden attempts: 0 / 0 in both guarded runs.

A pass instance is one adjacent pair of optimizer dumps. Both completeness
and soundness must discharge every algebraic, stateless-lookup and net
stateful-traffic obligation. This uses the redesign's admissible-run contract
and field-valued net traffic observable. VM legality transport and agreement
with the full powdr witness generator remain separate obligations; see
arie-btf/durable/what-equivalence-can-transport-to-the-spec.md. This experiment
does not silently add memory forwarding or execution-consecutiveness axioms.

The program option is explicit. Its table comes from independently decoding
ELF bytes, never dump.block. Selecting the intended executable is the caller's
input. The local guest ELF has SHA-256:
  6e71a26695939ff9634cced16010086ade7fa437f7c860ca83d1edf7f68c5290
All 1,190 block instructions and all 3,570 constant PC interactions matched.
Without this input, unmatched PC lookups remain undecided.

Implemented proof steps:
* Checked constant witnesses for dropped lookup-only and opaque columns.
* Reference lookup bounds, generic integer interval propagation and one-hot
  group bounds, with strict modular no-wrap checks.
* Exact, independently rechecked constant-coefficient polynomial combinations.
* Total quotient witnesses, with separate zero/nonzero denominator proofs and
  range-certified splitting of bounded sums (including squared differences).
* Exact polynomial multiples, rechecked by multiplication.
* Symbolic byte/range/XOR rows, conditional gate transfer and affine Booleanity.
* Field normalization of memory-receive multiplicities, including unary -1.
* Checked active-row side conditions before using the final global selector.
* Conservative stateful traffic equality and optional independent PC rows.
* Tuple-table rows under explicit base bus_map descriptors, with changed or
  malformed environments rejected; no universal tuple sizes are assumed.
PolySolver stays stdlib-only and circuit-agnostic; table and circuit facts stay
in redesign clients. Resource caps return Unknown and never manufacture a proof.

Primary local guidance:
  powdr-btf/durable/redesign-scope-mapping-polysolver.md
  powdr-btf/durable/polysolver-rules-d-o-c-soundness-argument.md
  powdr-btf/loose-ends/parked.md
  powdr-btf/journal/2026-10/2026-10-14-free-var-merge-witness-and-nonlinear-nowrap.md
  powdr-btf/journal/2026-10/2026-10-28-constant-hint-rejects-lookup-ranges-and-group-bounds.md
  powdr-btf/journal/2026-11/2026-11-05-lookup-only-witness-closed-part-and-narrowest-width-rule.md
  powdr-btf/journal/2026-11/2026-11-05-pc-lookups-are-a-trust-decision-not-algebra.md

Reproduce from this checkout (reuse the existing environment without reinstall):
  ../verifier/.venv/bin/python -m pytest tests/polysolver tests/redesign -q
  ../verifier/.venv/bin/python experiments/no_smt/benchmark.py \
    --output reports/recheck.json
  ../verifier/.venv/bin/python experiments/no_smt/benchmark.py \
    --program-elf ../powdr/openvm-riscv/guest-keccak/target/riscv32im-risc0-zkvm-elf/release/guest-keccak-stdin \
    --program-sha256 6e71a26695939ff9634cced16010086ade7fa437f7c860ca83d1edf7f68c5290 \
    --output reports/recheck-program.json
  ../verifier/.venv/bin/python -m src.redesign.cli check keccak 2099512 039 040 --stateful
The benchmark blocks SMT imports and all subprocesses except Git metadata.
Its JSON records source, corpus, audit and ELF hashes. Program-backed rows run
after ordinary congruence, so verified_without_program gives the exact default
policy shadow without rerunning the solver.

Baseline reproduction: run the same benchmark script by absolute path from the
detached verifier-no-smt-baseline checkout with --baseline and identical program
arguments. That mode imports the original solver/mapping plus only the shared
traffic audit and optional independent PC row checker. compare.py rejects
mismatched corpora, audits and program inputs before comparing full passes.

Evidence in this checkout:
  experiments/no_smt/RESULTS.json           per-pass totals and all gains
  reports/overnight-baseline.json          guarded baseline, complete records
  reports/overnight-final.json             guarded experimental records
  reports/overnight-final-tests.log        targeted full suite
  experiments/no_smt/inv_of_sum_residual.py remaining local-fragment countermodels
Reports are ignored by Git but retained in the throwaway checkout.

The next proof frontier

The remaining execution-bridge completeness obligations need a precise local
consecutive-window contract. Translating one instruction instance's clock and
previous timestamps preserves every algebraic/stateless polynomial but breaks
the optimizer's added chain. See exec_obstruction.py and traffic_match_results.txt.
A checked tuple-equality closure and checked alias proposals discharge 60/61 or
61/61 execution soundness directions, respectively, but add zero complete pass
pairs; they remain experiments and do not increase the reported metric.

Memory/solver residuals require reference memory-state facts, including x0 reads
and certified write/read forwarding. The old SMT encoder asserts x0 reads are
zero, but that is a program/configuration invariant, not generic memory-table
semantics. Any experiment using it is labelled separately and leaves the default
model unchanged. The inverse-of-sum residuals also need conditional lookup facts
and witnesses that may rename shared internal columns; simply adding stronger
polynomial rules cannot reconstruct information absent from the reference model.

Final validation: 438 PolySolver/redesign and experiment tests passed; Ruff lint passed.
Baseline time: 129.6 s; experimental time: 157.8 s.
Proof source SHA-256: 4a927b696c6ca1f9f2cc6fecbff356da3023b87188fa59f386bf83e43aa32ee5
Corpus SHA-256: 55077f28a2deb9c4f3536ec2f047a475726ecae1c6bb66d89fd42f3eb0a101a4
Shared audit SHA-256: 16ce34a405122cf05a6bc0543f5664b8bd721d274e82672b5079fd9666c0bdbf

Conditional architectural experiment (excluded from the default totals)

On all 368 solver/memory pass instances, explicitly granting the standard RV32
x0 initialization/no-write contract increases full discharge from 248 to 257
(+9, zero pass regressions). All gains are solver passes: 123 to 132; memory
remains 125. Fifty proved four-byte reference receives provide 200 zero
polynomials, closing 335 completeness obligations. The guarded experiment used
zero SMT calls. This is a model assumption beyond generic OpenVM memory, and
the default adapter is unchanged. See zero_register_results.txt for primary
source evidence, exact commands and the initialization/configuration boundary.

With an explicit ELF, the remaining 187 default-model pass instances are
61 exec_bus, 59 memory, 61 solver and 6 rule_based. Without that program input,
61 further remove_disconnected instances retain unmatched PC lookup obligations.
