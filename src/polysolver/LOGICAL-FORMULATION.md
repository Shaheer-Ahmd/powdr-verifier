# PolySolver: the rules as a calculus

PolySolver answers one kind of question: does a goal hold in every model of
the store? This document writes every rule in one notation. Above a bar are
the store facts the rule reads, in brackets is what it checks, and below the
bar is how it changes the store, or which goal it proves. Everything about
*when* a rule runs is kept apart, in the strategy (§6).

The notation follows three rule calculi: the finite-field-to-bitvector
calculus of Pertseva, Robert, Barrett and Parker (2026), the constant-array
calculus of Preiner, Niemetz and Barrett (2026), and Abstract DPLL
(Nieuwenhuis, Oliveras and Tinelli, 2004).

**Status.** This version has the basic rules: inputs, domains, accepted
equations, roots of a constraint in one variable, and the simplest queries.
The other rules will be added in this notation once the notation is agreed
(§9 lists them). The code is as of commit `e21687b`.

The typeset version is `LOGICAL-FORMULATION.typ` (compiled to
`LOGICAL-FORMULATION.pdf`). The two say the same thing.

## 1. Models and the store

**Model.** An assignment of a value in F_p to every variable that satisfies
the caller's constraints and ranges.

**State.** `S ∥ P`, or `⊥`.
- **S**, the store: a set of facts.
- **P**, the pending equations `x = t`: proposed, and not yet facts.
- **⊥**: the store has no model.

**Facts.** The shape of a fact says which part of the store holds it.

| Fact | Store part | Meaning |
|---|---|---|
| `e = 0` | algebraic constraint | the polynomial e is 0 |
| `x ↦ t` | accepted equation | x = t, and x is replaced by t everywhere |
| `lo ≤ x ≤ hi` | range | on x's representative ⟦x⟧ in [0, p) |
| `x ∈ {a, b, …}` | finite set | x is one of the values |
| `e ≠ 0` | non_zero_index | the polynomial e is not 0 |
| `onehot(x₁, …, xₙ)` | sum_to_one_group | x₁ + … + xₙ = 1, every xᵢ in [0, 1] |
| `f ≔ n/d` | Quotient | f = n / d if d ≠ 0, and 0 if d = 0 (as in Lean) |
| `f ≔ (c = 0 ? a : b)` | Case | f = a if c = 0, and b otherwise |

The last four appear only in rules not yet converted (§9). Quotient and Case
are definitions that a query brings with it.

**Domains.** `dom(x)` is the intersection of x's range and set facts. It is
the set of values x may take. Adding `lo ≤ x ≤ hi` or `x ∈ V` narrows it
(the old Meet). A set's least and greatest values bound its range (Hull).

**Rewriting.** Adding `x ↦ t` also rewrites S: x is replaced by t in every
algebraic constraint, and in the right side of every accepted equation.
Pending equations and queries are read through the accepted equations too.
x's own range and set facts stay with x; §4.3 moves them onto t.

**Invariant.** Every model satisfies every fact in S. Every store rule keeps
this true, so the rules may run in any order, and as often as wanted. The
order changes what is found and what it costs, never whether an answer is
right.

**Tags.** Every fact carries the tags of what it rests on. A fact a rule
writes rests on the facts that rule read. Verdicts report the tags, so every
answer names what it used. The rules below leave tags out.

## 2. How a rule is written

A **store rule** changes S or P:

```
  facts read            [ side condition ]
 ───────────────────────────────────────── Name ‹family›
  change
```

The change is one of:
- `+ φ`: add the fact φ to S (adding `x ↦ t` also rewrites S, §1);
- `P := …`: change the pending equations;
- `⊥`: the store has no model.

A **query rule** proves a goal, and changes nothing:

```
  facts read,  S ⊢ subgoals      [ side condition ]
 ────────────────────────────────────────────────── Name ‹family›
  S ⊢ goal
```

A goal is `e = 0`, or `e ≤ h` (on ⟦e⟧). `S ⊢ φ` reads "φ holds in every
model of S".

**Conventions.**
1. A premise without ⊢ is a fact in S. A premise `S ⊢ φ` is a goal that the
   query rules prove.
2. A side condition is about constants, polynomials and integer intervals
   only, never about a model. It is computed, and its data (a factorization,
   an interval) is what a check of the step would need.
3. A store rule applies only if its change is new. `+ lo ≤ x ≤ hi` applies
   only if it narrows dom(x). S is **saturated** when no store rule applies.
4. A rule holds no policy. When it is tried, in what order, and with what
   caps, is strategy (§6).
5. ⊥ is an outcome. What is done with it is strategy too.
6. ‹family› names the lemma the rule is an instance of (below).

**Notation.**
- `e ≡ e′`: equal as polynomials over F_p, after expanding.
- `⟦e⟧`: the representative of e's value, in [0, p).
- The **signed reading** of a constant c is the integer in (−p/2, p/2) that
  is congruent to c.
- `vars(e)`: the variables of e.
- `ival(e)`: for an affine e = c₀ + Σ cᵢ·xᵢ whose variables all have
  ranges, the interval of the integer c₀ + Σ cᵢ·⟦xᵢ⟧ over those ranges, with
  every c read signed.

**Families.** Each family is one lemma, and each rule is an instance of one.

| Family | Lemma | Rules so far |
|---|---|---|
| ‹EQ› equality | equals may replace equals; two facts about x hold together | Pin, Accept, NameRange, Zero, Match, SumSplit |
| ‹ZD› no zero divisors | a·b = 0 gives a = 0 or b = 0, in F_p | Roots |
| ‹NW› no wrap | an integer reading n of e is congruent to e mod p, so if n lies in [0, p) then n = ⟦e⟧ | Shift, Mirror, BoundQuery |
| ‹CC› case cover | every model lies in one of the cases | none yet (the case splits, §9) |
| ‹IN› input | the caller vouches for the fact, and a fresh name removes no model | Constraint, Range, RangeOf |

## 3. Inputs

The caller's facts define the models, so an input rule reads nothing.

```
 ─────────── Constraint ‹IN›
  + e = 0


              [ 0 ≤ lo ≤ hi < p ]
 ─────────────────────────────────── Range ‹IN›
  + lo ≤ x ≤ hi


              [ e is not a variable,  r fresh ]
 ─────────────────────────────────────────────── RangeOf ‹IN›
  + r − e = 0,   lo ≤ r ≤ hi
```

RangeOf is the caller's fact lo ≤ e ≤ hi about an expression e. The constraint
r − e = 0 only defines r: every model extends by r := e, so it removes no
model. Other rules read the pair like any constraint and range.
- **Example:** lo ≤ x + 2y ≤ hi becomes r − x − 2y = 0, with lo ≤ r ≤ hi.

## 4. Store rules

### 4.1 Domains

```
  [ dom(x) = ∅ ]
 ──────────────── Empty
  ⊥


  [ dom(x) = {v} ]
 ────────────────── Pin ‹EQ›
  + x ↦ v
```

- **Empty:** two facts about x that no value satisfies. The store has no model.
- **Pin** (was Collapse): x has one value left, so it is replaced by that value
  everywhere.

### 4.2 Roots (was D)

```
  e = 0      [ vars(e) = {x},  e ≡ c·(a₁·x + b₁)⋯(aₘ·x + bₘ),  c, aⱼ ≠ 0 ]
 ──────────────────────────────────────────────────────────────────── Roots ‹ZD›
  + x ∈ { −b₁/a₁, …, −bₘ/aₘ }
```

- **Why it's sound:** c ≠ 0, and F_p has no zero divisors, so some factor
  aⱼ·x + bⱼ is 0.
- **Examples:** x·(x − 1)·(x − 2) = 0 gives x ∈ {0, 1, 2}. 3x − 6 = 0 gives
  x ∈ {2}, and then Pin adds x ↦ 2.
- **Later:** the same rule over several variables, once the factors known to be
  nonzero are dropped (the nonzero-factor rules, §9).

### 4.3 Accepted equations

```
  (x = t) ∈ P      S ⊢ x − t = 0      [ x is not replaced yet,  x ∉ vars(t) ]
 ───────────────────────────────────────────────────────────────── Accept ‹EQ›
  + x ↦ t          P := P ∖ (x = t)
```

- **Was** I4. A pending equation enters S only once the query rules prove it.
- **Already replaced:** if x was replaced earlier, by x ↦ t′, the equation reads
  t′ = t. It is answered as the query t′ − t = 0 and adds nothing. So does an
  equation whose t reads as x.

Once x is replaced, no constraint mentions it, and no rule would read its
domain again. Three rules move the domain onto t:

```
  x ↦ y + b      dom(x) = D      [ D − b stays in [0, p) ]
 ─────────────────────────────────────────────────────── Shift ‹NW›
  + y ∈ D − b


  x ↦ b − y      dom(x) = D      [ b − D stays in [0, p) ]
 ─────────────────────────────────────────────────────── Mirror ‹NW›
  + y ∈ b − D


  x ↦ t      dom(x) = D      [ t affine, not y + b or b − y;  r fresh ]
 ────────────────────────────────────────────────────────────── NameRange ‹EQ›
  + r − t = 0,   r ∈ D
```

- **Was** RT.
- **D − b:** for a set, subtract b from each value; a set always stays in
  [0, p). For a range [lo, hi], it is [lo − b, hi − b], with b read signed,
  and it must stay within [0, p). b − D is the same with b − hi and b − lo.
- **Why it's sound:** x = t and x ∈ D hold in every model, so t ∈ D. For a
  range, y's integer reading ⟦x⟧ − b lies in [0, p), so it is ⟦y⟧ (‹NW›).
  NameRange's r is a fresh name, as in RangeOf.
- **Examples:** x ∈ [0, 255] and x ↦ y give y ∈ [0, 255]. x ∈ {0, 1, 2} and
  x ↦ y + 5 give y ∈ {p − 5, p − 4, p − 3}. x ∈ [0, 255] and x ↦ y + 3 give
  nothing, since x = 0 makes y = p − 3: the range would wrap.

## 5. Query rules

A query is first read through the accepted equations.

```
  [ e ≡ 0 ]
 ───────────── Zero ‹EQ›
  S ⊢ e = 0


  e′ = 0      [ e ≡ c·e′,  c ≠ 0 ]
 ───────────────────────────────── Match ‹EQ›
  S ⊢ e = 0


  S ⊢ G·t₁ = 0   …   S ⊢ G·tₙ = 0      [ e ≡ G·(t₁ + ⋯ + tₙ) ]
 ──────────────────────────────────────────────────────────── SumSplit ‹EQ›
  S ⊢ e = 0


  dom(x) for x ∈ vars(e)      [ e affine,  ival(e) ⊆ [0, h],  h < p ]
 ─────────────────────────────────────────────────────────────── BoundQuery ‹NW›
  S ⊢ e ≤ h
```

- **Zero and Match** (were trivial and N). Example: the constraint 2x − 2y = 0
  proves x − y = 0, with c = 2.
- **SumSplit** (was L). Example: g·a = 0 and g·b = 0 prove g·(a + b) = 0.
- **BoundQuery** (was Itv). e's integer reading lies in ival(e) ⊆ [0, h], so
  it is ⟦e⟧ (‹NW›). Example: x + 2y with x, y ∈ [0, 3] has ival [0, 9], so
  S ⊢ x + 2y ≤ 15.

## 6. Strategy (for the rules so far)

- **Inputs** come in calls from the caller. Each new constraint goes on a work
  list.
- **Store rules** read the work list until it is empty, so S is saturated. Roots
  reads a constraint once it mentions one variable, after rewriting. Pin follows
  any narrowing to one value. A constraint goes back on the list when it is
  rewritten.
- **Roots' switches:** one root is used only with the "constants" switch on,
  or with the "one-hot" switch for an x in [0, 1]. Several roots are used only
  with the one-hot switch. Roots finds the factorization from e's top-level
  factors as written, or from the whole of e when e reads x − c or x² − x.
- **Pending equations** come in one call (add_solved_all). They are checked
  one at a time, lowest index first, whenever the work list is empty. The
  caller's equations come first, in the caller's order. The check is Accept's
  premise S ⊢ x − t = 0, tried with Zero, Match, NoWrapSplit and
  NonzeroCancel (§9).
  A caller's equation that fails waits, and is checked again when something
  it reads changes. Right after Accept, Shift, Mirror or NameRange moves x's
  domain, and the work list reads the constraints that mentioned x.
- **Queries:** S ⊢ e = 0 tries Zero ∥ Match ∥ NoWrapSplit ∥ NonzeroCancel ∥
  SumSplit ∥ CaseQuery. Here `∥` means: in this order, and the first that
  proves the goal wins. SumSplit proves its subgoals with Zero, Match,
  NoWrapSplit and NonzeroCancel only, and takes the sum as the query is written.
  S ⊢ e ≤ h is BoundQuery.
- **⊥:** nothing is used, and the store stays as it was.

## 7. Correctness

- **Soundness, for any strategy.** Every store rule keeps the invariant (§1),
  and every query rule proves only goals that hold in every model of S. Each
  rule is an instance of its family's lemma (§2).
- **Termination.** Domains only shrink, each variable is replaced at most once,
  and fresh names come only from inputs and from NameRange, at most one per
  replaced variable.
- **No completeness.** A goal the rules don't prove is Unknown. It may still
  hold.

## 8. A run

Each step shows only the change, and the side-condition data on the right.

```
   3·x − 6 = 0,   y + z − 100·x − 100 = 0,   0 ≤ y ≤ 255    ∥   y = 100·x + 100 − z
⟹ Roots     + x ∈ {2}               3·x − 6 ≡ 3·(x − 2)
⟹ Pin       + x ↦ 2                 now y + z − 300 = 0, and P reads y = 300 − z
⟹ Accept    + y ↦ 300 − z           S ⊢ y + z − 300 = 0 by Match, c = 1
⟹ Mirror    + 45 ≤ z ≤ 300          300 − [0, 255] = [45, 300], within [0, p)
```

## 9. Names, code, and the rules still to convert

| Rule | Was | Code (`src/polysolver/solver.py`) |
|---|---|---|
| Constraint, Range, RangeOf | I1, I2, I3 | `add_premise`, `add_range`, `add_range_of` |
| Empty, and dom (Meet, Hull) | Empty, Meet, Hull | `_narrow_domain` |
| Pin | Collapse | `_substitute_pins`, `_substitute` |
| Roots | D | `_rule_d`, `_factor_roots` |
| Accept | I4 | `add_solved_all`, `_check_equation`, `_check_solved`, `_substitute`; order: `_run_queue` |
| Shift, Mirror, NameRange | RT | `_rule_rt`, `_rt_single`, `_rt_move` |
| Zero, Match | trivial, N | `_rule_n` |
| SumSplit | L | `_rule_l` |
| BoundQuery | Itv | `bounded`, `interval` |

**Still to convert** (proposed names; the old name in parentheses):
- **One-hot groups:** OneHotSum and OneHotSelect (O).
- **No wrap:** NoWrapPin (S′), NoWrapSplit (S), IntBound and IntBoundOpen (IB
  and its open end).
- **Nonzero factors:** NonzeroIndex, Roots over several variables, and Propose
  (NZ′); NonzeroCancel (NZ); ExcludeRoot (X).
- **Cases:** CaseFix (C), CaseQuery (QC).
- **Definitions and forks:** UnitCancel (U), SplitQuot (Q), SplitCase (I),
  Vacuous, AnyOf, and the forks themselves.
- **Proposed, not built:** gated ranges with OpenGate (I5, GR), CaseHull (H),
  LinComb (LC), QC's fork tier, and U and Q on the full query ladder.
