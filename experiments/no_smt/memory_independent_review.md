# Independent review of memory-interface removal certificates

Reviewed `src/redesign/memory_interface.py`, `src/redesign/memory_alias.py`,
and their use in `src/redesign/interface.py` against Step C/M5 of
`../arie-btf/verifier-redesign/verifier-redesign.typ`. The review concerns
the justification for removing memory rows, not merely successful polynomial
queries after adding the resulting equalities.

The current corpus's 59 changed-memory instances belong in the redesign
interface implementation. A general SMT call is unnecessary for the finite
matching proof. The independent review found no outstanding soundness defect
in the current implementation. This conclusion is conditional on the named
deterministic-memory cell-chain and timestamp contracts described below.

## Contracts and source polarity

The model has one input and one output boundary per concrete memory cell.
A receive consumes an earlier record, and therefore consumes its entire
argument tuple. Structurally recognized clock-web seeds have integer values
in `[0, 2^29)`. These are explicit model assumptions, not deductions from the
local algebraic constraints or optimizer hints. The planner reports both.
SMT cannot recover either contract from a dump that omits it.

The later reference-read API also exposes individually certified source
cells when another, provably distinct address space is unsupported. This
extension initially allowed an unresolved address-space row to be ignored,
which could invent nonaliasing and invalidate a partial certificate. The
review identified that issue; both the kernel and wrapper now block all
partial facts when any potentially active address space is unresolved.
Independent tests verify a concrete interleaving countermodel and retain
the supported cases of an explicit foreign address space or an inert row.

Removal equalities are constructed only from Before's checked memory plan.
Completeness may use them as Before consequences. Soundness must prove their
mapped equalities from After, rather than add them as After premises; the
reviewed `interface.py` implements this polarity. Kept-row pairing proposes
only which equality to check. Separate After-side role classification cannot
silently grant an inactive candidate row: its zero multiplicity remains a
Step C obligation.

## Integer claims and pointer certificates

* Multiplicities are independently proved to be `0`, `1`, or `-1`.
  Extracted roles must agree before they can identify timestamp seeds.
* Clock gaps require both polynomial implication and a complete signed
  integer window strictly inside `(-p,p)`. Thus a field equality whose actual
  integer residual is `p` or `-p` is rejected.
* Receive upper bounds reconstruct the source's positive limb combination,
  independently check limb ranges, prove the ungated identity with
  PolySolver, and check its complete no-wrap window. An extractor claiming
  an unknown selector equals one cannot grant an upper bound.
* Full pointers require an integer window in `[0,p)`. For a proposed low
  limb, both factors of an original source product must be proportional to
  the same affine residual. Every field root's possible integer lift inside
  that residual's complete window is enumerated. All admitted lifts must be
  divisible by the address modulus. The source itself is an `Implied` query,
  and proof/range support is retained.
* Self-referential and duplicate proposed base weights are rejected before
  coefficients enter a dictionary. The independent regressions cover both.

Consequently a pointer certificate proves a **necessary low-address
congruence**. It does not prove full address equality and does not choose a
carry root. Proposed groups separately prove equality of their full pointers.

## Complete alias coverage and forced-edge proof

All descriptors are reduced to a common divisor of their moduli. Groups
with the same normalized base and different offsets cannot be equal. A
same-base/same-offset ambiguity is unsupported, as are more than two bases.

For two bases, every concrete full-address collision requires one relative
low-address residue. The cover enumerates every critical residue and every
subset of its low-compatible cross-group collisions. The empty subset is
always retained. Thus independent high-address bits may prevent any subset
of low-bit coincidences from becoming full aliases. The cover is an
overapproximation of all concrete alias partitions; no nonalias premise is
introduced. Mixed moduli are handled by the common divisor.

For each covered partition, the graph contains one real vertex per send and
receive, one initial send, and one final receive per concrete cell. A real
send can feed a receive only if its checked relative time is at most that
receive's checked upper bound. Initial can feed any real receive. Final can
consume any real send but cannot consume initial. Every concrete memory
matching is in this graph, although the graph may contain extra matchings.

A feasible graph supplies a proposed removed receive/send edge. The edge
must appear in every feasible covered partition, and deleting it must make
perfect matching impossible in each one. This is a universal claim over a
finite overapproximation, not trust in the augmenting-path matcher's chosen
model. All removed sends and receives must be covered exactly, with no kept
partner or boundary removed. The constant-cell prefix path uses a stricter,
sufficient unique-matching condition; it is conservative, not a necessary
criterion for uniqueness.

Impossible abstract partitions may be skipped because no real execution
can inhabit them. If all partitions are impossible, the API returns
unsupported rather than a vacuous removal certificate. Group/world/edge/
matching resource caps also return unsupported, never a truncated proof.

## Independent verification

`tests/redesign/test_memory_independent.py` contains fourteen test cases:

1. Random two-base descriptor systems with moduli 4/8/16 and independently
   varying high-address bits; every sampled concrete partition is covered.
2. Exhaustive boundary assignments for one through four sends; every
   accepted constant-prefix pattern has exactly one matching.
3. Exhaustive small-field assignments to every accepted pointer certificate
   across twelve proposed product gadgets in F257.
4. Hostile self-referential and duplicate-weight proposals.
5. Hostile ungating of an unknown selector, then a separately proved selector.
6. F17 field equalities with genuine nonzero integer multiples of the modulus.
7. A full-pointer alias world that invalidates an apparently forced local pair.
8. An entirely infeasible alias overapproximation, which must fail closed.
9. Six source-partial cases: kernel/wrapper crossed with unknown active,
   explicit foreign, and unknown inactive address spaces. The unknown-active
   case checks all source constraints and the alternative full-tuple chain.

Combined with the owner's memory-plan and memory-alias tests, the reviewed
suite passes under the `NoSMT` import/subprocess guard with zero forbidden
attempts. The real AS2 regression checks all 141 removed pairs of
`2100224:021->022` over 156 covered partitions. The owner's exhaustive plan
inventory is `reports/memory-interface-plans-final.json`; these plan counts
must not be substituted for final per-pass Step B/Step C discharge counts.

The finite oracles validate the implemented arithmetic and graph reasoning;
they do not establish the external memory and timestamp contracts. Those
remain named preconditions in every accepted removal plan.
