No-SMT verifier: completed M5 frontier

Throwaway branch: experiment/no-smt-overnight-2026-11-07
Checkout: /Users/shaheer/powdr-verifier/verifier-no-smt-overnight
Original checkout: clean, polysolver/rules-interface at 8333e6c.

Per-pass results (your run-3 table -> final fully discharged / steps):

pass                               completeness           soundness
exec_bus                           0 -> 61/61             61 -> 61/61
loop_iteration                     184 -> 184/184         184 -> 184/184
solver                             146 -> 184/184         173 -> 184/184
remove_trivial                     184 -> 184/184         184 -> 184/184
remove_free                        184 -> 184/184         184 -> 184/184
remove_disconnected                245 -> 245/245         184 -> 245/245
simplify_exhaustive                184 -> 184/184         184 -> 184/184
trivial_simp                       245 -> 245/245         245 -> 245/245
rule_based                         240 -> 245/245         243 -> 245/245
substitute_bus_interactio_fields   184 -> 184/184         184 -> 184/184
memory                             125 -> 184/184         184 -> 184/184
low_degree_bus                     184 -> 184/184         184 -> 184/184
inlining                           61 -> 61/61            61 -> 61/61
range_constraints                  61 -> 61/61            61 -> 61/61
final                              61 -> 61/61            61 -> 61/61

Every final direction has zero errors, unmapped columns and undecided goals.
SMT calls / forbidden attempts: 0 / 0. Source stayed unchanged during the run.
The baseline was the constraints/stateless run at 6acbc07.
The final run additionally checks M5 paired interface fields under the explicit
contracts below. See RESULTS.json for metadata and per-pass machine-readable data.

Decision: implement the measured cases in the redesign and generic PolySolver;
none of these cases needs an SMT fallback under the selected profiles. All
14,625 original undecided obligations have an entry in CASE_DECISIONS.jsonl,
each linked to its verified complete candidate direction. The exact 332-case
solver replay and 596-case profile comparison are retained in reports/.

Required profile for this full result:
* --interface: documented M5 ordered execution and deterministic memory chains,
  certified source read-from facts and existing receive-byte/clock contracts.
* --program-elf / --program-sha256: independently selected and decoded program.
  Program rows never come from dump.block.
* --rv32-zero-register: explicitly selected standard RV32 AS1 cell-zero invariant.
  It is not silently enabled or inferred from an ELF. Without it, the frozen
  solver-only run discharges completeness 148/184 and soundness 184/184.
  Enabling only this flag proves all 596 remaining exact queries. This is a
  sufficient-profile comparison, not a claim of minimal logical necessity.

This is local equivalence under the declared admissible-run interface model.
The separate global VM legality/witness-generator transport theorem is outside
this measurement. See ../../FRONTIER_NOTES.txt for decisions and boundaries,
including incomplete transitive alias attribution in 40 profile proof traces.

Implemented:
* Explicit legacy ordered execution contracts; candidate links/roles are goals.
* All 59 changed-memory alignments, 2,416 certified interior pairs; active
  unresolved address spaces block potentially invalid partial read facts.
* Source-only read facts and configured tuple/conditional lookup ranges.
* Generic finite identities, conditional ranges, affine uniqueness, exact
  cancellation and bounded root cases; PolySolver stays circuit-oblivious.
* Checked source definition/factor aliases and partial inverse witnesses.
* Candidate-only renaming with exhaustive piecewise witnesses; every original
  constraint, lookup and interface goal is replayed in every branch.

Reproduce from this checkout without reinstalling the shared environment:

  ../verifier/.venv/bin/python -m pytest tests/polysolver tests/redesign -q
  ../verifier/.venv/bin/python experiments/no_smt/frontier_benchmark.py \
    --output reports/recheck-frontier.json --rv32-zero-register \
    --program-elf ../powdr/openvm-riscv/guest-keccak/target/riscv32im-risc0-zkvm-elf/release/guest-keccak-stdin \
    --program-sha256 6e71a26695939ff9634cced16010086ade7fa437f7c860ca83d1edf7f68c5290

The runner blocks solver imports and all non-Git subprocesses. It journals
completed directions and retains exhaustive residual queries and witness
certificates. Omit --rv32-zero-register and add --passes solver for the exact
profile boundary measurement. CLI checks also support --interface and
--rv32-zero-register; --json includes the piecewise certificate when used.

Validation: 621 tests passed; JSON export regression passed; Ruff passed.
Independent finite-field/alias oracles and a python -S stdlib check also passed;
see independent_final_review.txt and independent_final_oracle.py.

Source SHA-256: bd700469a61d739437366d925f89ffb4c362f1b3ebea0961d62d72ed3d89bb4b
Corpus SHA-256: 55077f28a2deb9c4f3536ec2f047a475726ecae1c6bb66d89fd42f3eb0a101a4
ELF SHA-256: 6e71a26695939ff9634cced16010086ade7fa437f7c860ca83d1edf7f68c5290
Full guarded sweep: 1058.4 seconds.

Full evidence: reports/frontier-final.json, its .steps.jsonl/.witnesses.json,
reports/frontier-solver-final-ledger.json, reports/frontier-profile-boundary.json,
reports/frontier-exec.json, reports/memory-interface-plans-final.json.
Reports are ignored by Git and retained in this checkout; RESULTS.json hashes
the important evidence. NET_TRAFFIC_CHECKPOINT.txt/NET_TRAFFIC_RESULTS.json are
the earlier historical net-traffic checkpoint, superseded by this report.
