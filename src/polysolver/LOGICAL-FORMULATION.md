# PolySolver: the rules as a calculus

<!-- Typeset version: LOGICAL-FORMULATION.typ, compiled to LOGICAL-FORMULATION.pdf. Keep the two in sync. -->

PolySolver searches for proofs over F_p. Write Γ ⊢ q when the rules derive q
from the assumptions Γ. Soundness means that every model of Γ satisfies each
such q. The solver returns Implied when it finds a proof and Unknown when its
search ends without one. Part A gives the rules, and why each is sound where
that is not obvious. Part B gives the solver: what it records, how its state
changes, and where it uses each rule.

An Implied answer comes with a *certificate*: its derivation, a tree of Part A
rules whose leaves are the caller's facts and the query's definitions. A
checker, such as one written in Lean, verifies each step against its rule;
since every rule is sound, every model of Γ then satisfies q, without trusting
the solver. Part A is thus the vocabulary of certificates, and each arrow in
Part B names the rules that a record's derivation gains.

# Part A. The logic

## A1. Facts and models

**Models.** p is an odd prime. A model M gives each variable a value in F_p.
For a polynomial e,
⟦e⟧ is the integer in [0, p) that stands for e's value in M. The examples take
p = 2³¹ − 2²⁷ + 1 = 2013265921.

The *signed value* of a constant c is the integer in (−p/2, p/2) congruent to
c. An affine e is written w₀ + w₁·x₁ + ⋯ + wₙ·xₙ, with distinct xᵢ and each wᵢ
the signed value of its coefficient. Its *integer value* in M is the ordinary
integer N(e) = w₀ + Σ wᵢ·⟦xᵢ⟧, not reduced mod p. For a variable,
N(x) = ⟦x⟧; for an expression, N(e) can be negative or above p.

**Facts.** A fact holds in a model as the table says. A model of a set of
facts is a model in which all of them hold.

| Fact | Holds in M when |
|---|---|
| `e = 0` | e's value is 0 |
| `e ≠ 0` | e's value is not 0 |
| `lo ≤ e ≤ hi` | lo ≤ ⟦e⟧ ≤ hi, for integers lo and hi: a *range*. As ⟦e⟧ lies in [0, p), it never holds if lo > hi, hi < 0 or lo ≥ p |
| `e ∈ D` | ⟦e⟧ ∈ D, for a finite set of integers D: a *finite set* |
| `L ≤ N(e) ≤ H` | L ≤ N(e) ≤ H, for an affine e and integers L and H: an *integer range* |
| `onehot(x₁, …, xₙ)` | one xᵢ is 1, and the others are 0 |
| `g ≠ 0 ⇒ lo ≤ e ≤ hi` | lo ≤ e ≤ hi, or g = 0: a *gated range* |
| `AnyOf(G₁, …, Gₖ)` | for some i, every fact in the list Gᵢ holds |
| `⊥` | never |

e ∈ [lo, hi] is another way to write lo ≤ e ≤ hi, and N(e) = 0 stands for
0 ≤ N(e) ≤ 0. Two facts hold in every model and need no premises:
0 ≤ e ≤ p − 1 for any e (FullRange, A3), and c ≠ 0 for a nonzero constant c
(NonzeroConst, A6).

**Definitions.** A query may define variables that the caller's facts do not
mention. A definition of f is a fact about f:

| Definition | Holds in M when |
|---|---|
| `f ≔ t` | f − t = 0 |
| `f ≔ (c = 0 ? a : b)` | f = a if c = 0, and f = b otherwise: a *Case* |
| `f ≔ n/d` | the Case f ≔ (d = 0 ? 0 : n·d⁻¹) holds |

The branches a and b may be Cases themselves. d⁻¹ stands for the inverse of
d; only UnitCancel uses it, and only where d ≠ 0.

**Derivations.** Γ is a set of facts: the caller's facts, the query's
definitions, and, inside Split or Cases, the case's assumption. `Γ ⊢ φ` means
the rules derive φ from Γ; every fact in Γ is derived from Γ. `Γ ⊨ φ` means φ
holds in every model of Γ. Each rule is sound, so

```
  Γ ⊢ φ  ⇒  Γ ⊨ φ
```

Derivations are monotone: if Γ ⊆ Γ′, everything derived from Γ is derived
from Γ′.

**Rules.** A rule is written

```
  premises
  [ side condition ]
  ──────────────────
  conclusion
```

1. The premises and the conclusion are facts derived from Γ. Split, Cases and
   Define also have premises `Γ, ψ ⊢ φ`: φ derived with the assumption ψ
   added.
2. A premise may also be a *condition*: a statement about constants only,
   such as c ≠ 0 for a constant c, or H < p. It holds in every model or in
   none, so it is checked rather than derived. Conditions come after the
   facts.
3. The side condition, in brackets, is about the form of polynomials: ≡, which
   variables occur, being affine. It never mentions a model. Conditions and
   side conditions contain exactly what soundness needs; when the solver
   applies a rule is a matter for Part B.
4. Letters such as e, x, D and φ stand for any polynomial, variable, finite
   set or fact, and lo, hi, L, H and j for integers. A letter that appears in
   a set or a bound, such as a and b in Invert, stands for a constant. Within
   a rule, a letter means the same thing each time.
5. Premises are matched up to ≡: a fact φ′ meets a premise φ when φ′ ≡ φ;
   for example, e′ = 0 meets e = 0 when e′ ≡ e.
6. Every fact follows from ⊥ (ExFalso, A5).

**Notation.**
- `e ≡ e′`: e and e′ are equal as polynomials over F_p, after expanding. For
  facts, `φ ≡ φ′`: the same kind of fact, with the same sets and constants,
  and polynomials that are ≡ place by place.
- `vars(e)`: the variables of e.
- In a set written with braces, a field value stands for its representative:
  {−b/a} is {⟦−b/a⟧}.
- `a·(D − b)`: the set {⟦a·(v − b)⟧ : v ∈ D}.
- `φ[x ≔ t]`: φ with x replaced by t in all its polynomials. It is only
  compared, so it may have a polynomial where a fact has a variable.

## A2. Equality

Equal values may replace each other, and a polynomial that is 0 stays 0 when
scaled. Scaling one that is not 0 needs a factor that is not 0: NonzeroMul
(A6).

#### Zero

```
  [ e ≡ 0 ]
  ─────────
  e = 0
```

#### Match

```
  e′ = 0
  [ e ≡ c·e′ ]
  ────────────
  e = 0
```

*Example:* 2x − 2y = 0 gives x − y = 0, with c = 2⁻¹.

#### SumSplit

```
  G·t₁ = 0   …   G·tₙ = 0
  [ e ≡ G·(t₁ + ⋯ + tₙ) ]
  ───────────────────────
  e = 0
```

*Example:* g·a = 0 and g·b = 0 give g·(a + b) = 0.

#### Rewrite

```
  x − t = 0      φ
  [ φ[x ≔ t] ≡ φ′[x ≔ t];  no integer range in φ ]
  ─────────────────────────────────────────────────
  φ′
```

Sound: in a model of x − t = 0, x has the value of t, so each polynomial of φ
has the same value as its image in φ[x ≔ t], and the same holds for φ′. Since
φ[x ≔ t] ≡ φ′[x ≔ t], φ and φ′ are facts of the same kind whose polynomials
have equal values place by place, and whether such a fact holds depends only
on those values. That fails for an integer range, even one inside an AnyOf,
since N(e) depends on how e is written: with x − (y − 3) = 0 and ⟦y⟧ = 1,
N(x) = p − 2 but N(y − 3) = −2. The rule works both ways: φ′ may be
φ[x ≔ t], or φ may be φ′[x ≔ t]. With several equations, it applies once for
each. *Examples:*
- x − 2 = 0 turns y + z − 100·x − 100 = 0 into y + z − 300 = 0.
- x − t = 0 turns x ∈ D into t ∈ D, and t ∈ D into x ∈ D.
- m − 1 = 0 turns the fact 1 ≠ 0 into m ≠ 0.
- x − t = 0 and r − t = 0 turn x ∈ D into r ∈ D, in two steps through t ∈ D.

## A3. Ranges and finite sets

A range lo ≤ e ≤ hi and a finite set e ∈ D say where ⟦e⟧ lies. These rules
derive and combine them; Hull and Enumerate turn one kind into the other.

#### FullRange

```
  ─────────────
  0 ≤ e ≤ p − 1
```

It stands for the range of a variable that has no range of its own.

#### Weaken

```
  lo ≤ e ≤ hi      lo′ ≤ lo      hi ≤ hi′
  ───────────────────────────────────────
  lo′ ≤ e ≤ hi′
```

*Example:* x + 2y ∈ [0, 9] gives x + 2y ∈ [0, 15].

#### Hull

```
  e ∈ D      D ≠ ∅
  ─────────────────
  min D ≤ e ≤ max D
```

*Example:* x ∈ {0, 1, 2} gives 0 ≤ x ≤ 2.

#### Enumerate

```
  lo ≤ e ≤ hi
  ───────────────────────
  e ∈ {lo, lo + 1, …, hi}
```

*Example:* 2 ≤ x ≤ 2 gives x ∈ {2}.

#### Meet

```
  lo ≤ e ≤ hi      lo′ ≤ e ≤ hi′
  ───────────────────────────────
  max(lo, lo′) ≤ e ≤ min(hi, hi′)
```

*Example:* x ∈ [0, 255] and x ∈ [3, 300] give x ∈ [3, 255].

#### MeetSet

```
  e ∈ D      e ∈ D′
  ─────────────────
  e ∈ D ∩ D′
```

#### Filter

```
  e ∈ D      lo ≤ e ≤ hi
  ─────────────────────────
  e ∈ {v ∈ D : lo ≤ v ≤ hi}
```

*Example:* x ∈ {1, 2, 300} and x ∈ [0, 255] give x ∈ {1, 2}.

#### Pin

```
  e ∈ {v}
  ─────────
  e − v = 0
```

#### Invert

```
  a·y + b ∈ D      a ≠ 0
  ──────────────────────
  y ∈ a⁻¹·(D − b)
```

Sound: y = a⁻¹·((a·y + b) − b). A range moves onto y by IntBound (A7)
instead. *Example:* y + 5 ∈ {0, 1, 2} gives y ∈ {p − 5, p − 4, p − 3}.

#### ExcludeRoot

```
  e − v ≠ 0      e ∈ D
  ────────────────────
  e ∈ D ∖ {v}
```

*Example:* x ≠ 0 and x ∈ {0, 1, 2} give x ∈ {1, 2}. NonzeroMul, with
the constant a⁻¹, turns a·x + b ≠ 0 into x − v ≠ 0, with v = −b/a.

#### ExcludeLow

```
  e − lo ≠ 0      lo ≤ e ≤ hi
  ───────────────────────────
  lo + 1 ≤ e ≤ hi
```

A root inside a range would leave two pieces, which no range can hold, so only
a root at an end is removed. *Example:* x ≠ 0 and x ∈ [0, 255] give
x ∈ [1, 255].

#### ExcludeHigh

```
  e − hi ≠ 0      lo ≤ e ≤ hi
  ───────────────────────────
  lo ≤ e ≤ hi − 1
```

#### OpenGate

```
  g ≠ 0 ⇒ lo ≤ e ≤ hi      g ≠ 0
  ──────────────────────────────
  lo ≤ e ≤ hi
```

*Example:* m ≠ 0 ⇒ v − 1 ∈ [0, 255] and m − 1 = 0. Rewrite with m − 1 = 0
turns 1 ≠ 0 (NonzeroConst) into m ≠ 0, and OpenGate gives v − 1 ∈ [0, 255].

## A4. Definitions

A Case takes the value of the branch that its condition picks, and a new name
may stand for any expression.

#### CaseZero

```
  f ≔ (c = 0 ? a : b)      c = 0
  ──────────────────────────────
  f ≔ a
```

When a is a polynomial, f ≔ a is the fact f − a = 0 (A1); when a is a Case,
it is a definition again.

#### CaseNonzero

```
  f ≔ (c = 0 ? a : b)      c ≠ 0
  ──────────────────────────────
  f ≔ b
```

#### Define

```
  Γ, r − e = 0 ⊢ φ
  [ r ∉ vars(e), and r occurs in no fact of Γ and not in φ ]
  ──────────────────────────────────────────────────────────
  Γ ⊢ φ
```

Sound: every model of Γ extends to r, by giving r the value of e. The
extension satisfies Γ and r − e = 0, so φ holds in it, and φ does not
mention r. *Example:* the solver names x + 2y as r, with r − x − 2y = 0, and
proves a goal about x and y from r's range; the goal holds without r.

## A5. Disjunction and contradiction

AnyOf proves a disjunction from one of its options. EmptySet, EmptyRange and
Conflict find that no model exists, and ExFalso then gives any fact.

#### AnyOf

```
  for some i:  every g ∈ Gᵢ
  ─────────────────────────
  AnyOf(G₁, …, Gₖ)
```

#### ExFalso

```
  ⊥
  ─
  φ
```

#### EmptySet

```
  e ∈ ∅
  ─────
  ⊥
```

MeetSet, Filter and ExcludeRoot give e ∈ ∅ from facts that no value
satisfies.

#### EmptyRange

```
  lo ≤ e ≤ hi      hi < lo
  ────────────────────────
  ⊥
```

Meet gives such a range from two ranges that do not overlap.

#### Conflict

```
  e ≠ 0      e = 0
  ────────────────
  ⊥
```

## A6. No zero divisors

In F_p, a·b = 0 only if a = 0 or b = 0.

#### NonzeroConst

```
  [ e ≡ c,  c a nonzero constant ]
  ────────────────────────────────
  e ≠ 0
```

#### NonzeroMul

```
  a ≠ 0      b ≠ 0
  [ e ≡ a·b ]
  ─────────────────
  e ≠ 0
```

With a constant a, it scales a fact b ≠ 0, and a ≠ 0 is needed there too:
0·b is 0 whatever b is. *Examples:*
- 2x − 2 ≠ 0 gives x − 1 ≠ 0, with a = 2⁻¹ and 2⁻¹ ≠ 0 by NonzeroConst.
- x ≠ 0 and y − 1 ≠ 0 give x·y − x ≠ 0.

#### Cancel

```
  F·G = 0      G ≠ 0
  ──────────────────
  F = 0
```

*Example:* (a − f)·(f + 256 − a) = 0 and f + 256 − a ≠ 0 give a − f = 0.
With several nonzero factors G₁, …, Gₘ, Cancel applies once for each:
F·G₁⋯Gₘ = 0 is (F·G₁⋯Gₘ₋₁)·Gₘ = 0.

#### Roots

```
  F = 0      c ≠ 0      a₁, …, aₙ ≠ 0
  [ F ≡ c·(a₁·x + b₁)⋯(aₙ·x + bₙ) ]
  ───────────────────────────────────
  x ∈ { −b₁/a₁, …, −bₙ/aₙ }
```

Sound: c ≠ 0, so one factor is 0. *Example:* x·(x − 1)·(x − 2) = 0 gives
x ∈ {0, 1, 2}.

#### UnitCancel

```
  d₁ ≠ 0   …   dₖ ≠ 0      q′ = 0
  [ q′ ≡ (d₁⋯dₖ)·q modulo the polynomials dᵢ·dᵢ⁻¹ − 1 ]
  ──────────────────────────────────────────────────────
  q = 0
```

Sound: where each dᵢ ≠ 0, dᵢ·dᵢ⁻¹ − 1 = 0, so q′ and (d₁⋯dₖ)·q have the same
value, and q = 0 if and only if (d₁⋯dₖ)·q = 0. The dᵢ are usually the d
whose inverses occur in q, but the list may hold others: one whose inverse q
does not contain only multiplies q by a factor that is not 0. *Example:* with
s ≠ 0 and f ≔ 1/s, the goal s·(1 − s·f) = 0 becomes s − s²·s⁻¹ = 0. Times s
it is s² − s² ≡ 0.

## A7. Integer values

These rules work with integer values (A1). Interval and IntervalGroup give an
integer range from the ranges of e's variables. The other rules connect N(e)
with e through two facts:
- N(e) is congruent to e mod p, since each signed value is congruent to its
  coefficient. So ⟦e⟧ = N(e) mod p, and e = 0 if and only if N(e) is a
  multiple of p.
- The only multiple of p in (−p, p) is 0.

In the side conditions below, the integers w₀, w and wᵢ are signed values:
e ≡ w·x + r means that w is the signed value of x's coefficient in e, so that
N(e) = w·⟦x⟧ + N(r).

A constraint stored scaled, such as 2⁻¹·x − y = 0, can have an integer range
too wide for ExactZero until it is multiplied through; B3 (Scaling) says how
the solver does that.

#### Interval

```
  l₁ ≤ x₁ ≤ h₁   …   lₙ ≤ xₙ ≤ hₙ
  [ e ≡ w₀ + w₁·x₁ + ⋯ + wₙ·xₙ ]
  ──────────────────────────────────────────────────────────
  w₀ + Σ min(wᵢ·lᵢ, wᵢ·hᵢ) ≤ N(e) ≤ w₀ + Σ max(wᵢ·lᵢ, wᵢ·hᵢ)
```

Sound: each wᵢ·⟦xᵢ⟧ lies between wᵢ·lᵢ and wᵢ·hᵢ. A variable with no range of
its own has 0 ≤ x ≤ p − 1 (FullRange). *Examples:*
- x + 2y with x, y ∈ [0, 3]: 0 ≤ N(x + 2y) ≤ 9.
- x − 3 with x ∈ [0, 255]: −3 ≤ N(x − 3) ≤ 252.

#### IntervalGroup

```
  L ≤ N(r) ≤ H      onehot(x₁, …, xₘ)
  [ e ≡ r + w₁·x₁ + ⋯ + wₘ·xₘ,  no xᵢ in r ]
  ──────────────────────────────────────────
  L + min wᵢ ≤ N(e) ≤ H + max wᵢ
```

wᵢ is 0 for a member not in e. Sound: exactly one member xₖ is 1, so
N(e) = N(r) + wₖ. *Example:* with onehot(l₀, l₁, l₂, l₃) and b ∈ [0, 7],
r = b − 31 has −31 ≤ N(r) ≤ −24, so e = 8·l₁ + 16·l₂ + 24·l₃ + b − 31 has
−31 ≤ N(e) ≤ 0.

#### ExactZero

```
  e = 0      L ≤ N(e) ≤ H      −p < L      H < p
  ──────────────────────────────────────────────
  N(e) = 0
```

Sound: e = 0 makes N(e) a multiple of p, and the only one in (−p, p) is 0. So
e = 0 becomes an equation between ordinary integers. *Example:*
x + 2y − 5 = 0 with x ∈ [0, 3] and y ∈ [0, 255] has −5 ≤ N(x + 2y − 5) ≤ 508,
so N(x + 2y − 5) = 0: x + 2y = 5 as integers.

*Limit.* ExactZero is the only rule that turns e = 0 into an equation between
integers, and it needs the window [L, H] inside (−p, p). If the window lies
around another multiple of p, or contains more than one, ExactZero does not
apply, and neither do IntBound and IntBoundGroup, which need N(e) = 0.
*Example:* x + y + 2 = 0 with x, y ∈ [p − 5, p − 1] has
2p − 8 ≤ N(x + y + 2) ≤ 2p. Only N = 2p fits, which makes x = y = p − 1, but
the rules of A7 do not derive it.

#### Reduce

```
  L ≤ N(e) ≤ H      0 ≤ L      H < p
  ──────────────────────────────────
  L ≤ e ≤ H
```

Sound: N(e) lies in [0, p) and is congruent to e, so ⟦e⟧ = N(e). *Example:*
0 ≤ N(x + 2y) ≤ 9 gives x + 2y ∈ [0, 9].

*Limit.* Reduce needs the window [L, H] inside [0, p). Two kinds of window
give no range of e:
- one that crosses a multiple of p, since e's values then wrap around p:
  −3 ≤ N(x − 3) ≤ 252, for x ∈ [0, 255], has x = 0 making x − 3 = p − 3, and
  x = 3 making it 0;
- one that lies wholly in another stretch [j·p, (j + 1)·p), whose range would
  be sound: −300 ≤ N(r − 300) ≤ −45 means r − 300 ∈ [p − 300, p − 45], but
  Reduce does not derive it.

#### NonzeroInterval

```
  L ≤ N(G) ≤ H      j·p < L      H < (j + 1)·p
  ────────────────────────────────────────────
  G ≠ 0
```

Sound: no multiple of p lies in [L, H], so N(G) is not one, and G ≠ 0.
*Example:* f + 256 − a with a, f ∈ [0, 255] has 1 ≤ N(f + 256 − a) ≤ 511
and j = 0, so f + 256 − a ≠ 0.

#### IntBound

```
  N(e) = 0      L ≤ N(r) ≤ H      w > 0
  [ e ≡ w·x + r,  x ∉ vars(r) ]
  ───────────────────────────────────────
  max(0, ⌈−H/w⌉) ≤ x ≤ min(p − 1, ⌊−L/w⌋)
```

Sound: as x ∉ vars(r), N(e) = w·⟦x⟧ + N(r), so w·⟦x⟧ = −N(r) lies in [−H, −L];
and ⟦x⟧ lies in [0, p). The conclusion bounds ⟦x⟧ itself, so it never wraps
around p. L and H may be any integers, as the rule is exact integer
arithmetic. If no x fits, for instance when L > 0, the conclusion has hi < lo,
and EmptyRange gives ⊥. For a negative coefficient, apply the rule to −e = 0
(Match, c = −1). *Examples:*
- x + 2y − 5 = 0 with x ∈ [0, 3] and y ∈ [0, 255]: ExactZero gives
  N(x + 2y − 5) = 0. For y, r = x − 5 has −5 ≤ N(r) ≤ −2, so
  y ∈ [⌈2/2⌉, ⌊5/2⌋] = [1, 2]. Then for x, r = 2y − 5 has −3 ≤ N(r) ≤ −1, so
  x ∈ [1, 3].
- A negative coefficient: x − 2y + 3 = 0 with x ∈ [0, 5] and y ∈ [0, 255].
  Match gives −x + 2y − 3 = 0, whose integer range [−8, 507] gives N = 0 by
  ExactZero. For y, r = −x − 3 has −8 ≤ N(r) ≤ −3, so
  y ∈ [⌈3/2⌉, ⌊8/2⌋] = [2, 4].
- Moving a range: x ∈ [0, 255] and x + y − 300 = 0, with y unranged. The
  integer range [−300, p − 46] gives N = 0, and for y, r = x − 300 has
  −300 ≤ N(r) ≤ −45, so y ∈ [45, 300].

*Limit.* IntBound takes any integers L and H; its limit is its premise
N(e) = 0, which only ExactZero gives, from a window of N(e) inside (−p, p).
When Interval gives both windows from the same ranges, with x ∈ [lₓ, hₓ],
e's window is [L + w·lₓ, H + w·hₓ]. So IntBound needs −p < L + w·lₓ and
H + w·hₓ < p: r's window must leave room for w·⟦x⟧ inside (−p, p). It fails
to in two ways:
- r reaches too low: L + w·lₓ ≤ −p. As w·lₓ ≥ 0, r's window alone reaches
  −p, as when e has a coefficient whose signed value is near −p/2. In
  x + 2⁻¹·z = 0 with z ∈ [0, 3], 2⁻¹ has signed value −(p − 1)/2, so N(r)
  reaches −3·(p − 1)/2. Scaling (B3) multiplies e by 2 first, to 2·x + z.
- r and w·⟦x⟧ reach too high together: H + w·hₓ ≥ p. The wider x's range and
  the larger w, the less room r has at the top.
  - For an x with no range of its own, [lₓ, hₓ] = [0, p − 1], and in effect
    only w = 1 with −p < L and H ≤ 0 fits. The third example fits, as
    r = x − 300 stays below 0. x + y + 5 = 0 with x ∈ [0, 255] does not: for
    y, r = x + 5 has 5 ≤ N(r) ≤ 260, so y ∈ [p − 260, p − 5] is not derived.
  - For an x whose range lies near p: in ExactZero's example x + y + 2 = 0
    with x, y ∈ [p − 5, p − 1], r = y + 2 has N(r) ≤ p + 1, so
    H + w·hₓ = 2p.

IntBoundGroup has the same limit, with IntervalGroup's window.

#### IntBoundGroup

```
  N(e) = 0      L ≤ N(r) ≤ H      onehot(x₁, …, xₘ)      −wᵢ ∉ [L, H]
  [ e ≡ r + w₁·x₁ + ⋯ + wₘ·xₘ,  no xⱼ in r ]
  ───────────────────────────────────────────────────────────────────
  xᵢ ∈ {0}
```

wⱼ is 0 for a member not in e. Sound: the member xₖ that is 1 gives
N(e) = N(r) + wₖ, so −wₖ = N(r) lies in [L, H], and xᵢ is not that member.
Members known to be 0 can be dropped from the group first (Pin, Rewrite and
OneHotSum), which narrows IntervalGroup's range and helps ExactZero apply.
*Example:* onehot(l₀, l₁, l₂, l₃) and 8·l₁ + 16·l₂ + 24·l₃ + b − 31 = 0 with
b ∈ [0, 7]. IntervalGroup gives −31 ≤ N(e) ≤ 0, so N(e) = 0 by ExactZero.
r = b − 31 has −31 ≤ N(r) ≤ −24, so the member that is 1 has weight in
[24, 31]: l₀, l₁, l₂ ∈ {0}, and OneHotLast gives l₃ ∈ {1}.

#### NoWrap

```
  G·e = 0      lᵢ ≤ aᵢ ≤ hᵢ (each i)      Aₖ ≤ N(Lₖ) ≤ Bₖ (each k)
  cᵢ ≠ 0, dₖ ≠ 0 (each i, k)      Σ ⟦cᵢ⟧·hᵢ + Σ ⟦dₖ⟧·max(Aₖ², Bₖ²) < p
  [ e ≡ Σ cᵢ·aᵢ + Σ dₖ·Lₖ²,  each Lₖ affine,  T an aᵢ or an Lₖ ]
  ────────────────────────────────────────────────────────────────
  G·T = 0
```

Sound: the integer I = Σ ⟦cᵢ⟧·⟦aᵢ⟧ + Σ ⟦dₖ⟧·N(Lₖ)² is congruent to e, each of
its terms is at least 0, and the condition puts I below p. Where G ≠ 0, e = 0,
so I is a multiple of p in [0, p), which is 0, and every term is 0. As each
⟦cᵢ⟧ and ⟦dₖ⟧ is positive, ⟦aᵢ⟧ = 0, and N(Lₖ) = 0, so Lₖ = 0. Where G = 0,
G·T = 0. G may be 1. *Examples:*
- x + y² = 0 with x, y ∈ [0, 100] gives x = 0 and y = 0, since
  100 + 100² = 10,100 < p.
- g·(a + b) = 0 with a, b ∈ [0, 10] gives g·a = 0.

#### OneHotSum

```
  x₁ + ⋯ + xₙ − 1 = 0      0 ≤ xᵢ ≤ 1 (each i)      n < p
  ───────────────────────────────────────────────────────
  onehot(x₁, …, xₙ)
```

Sound: the integer sum lies in [0, n] ⊆ [0, p) and is congruent to 1, so it
is 1. A sum equal to 0 instead makes every xᵢ 0, by NoWrap. *Example:*
a + b + c − 1 = 0 with a, b, c ∈ [0, 1] gives onehot(a, b, c).

## A8. Case cover

Every model falls in one of the cases. For variables V, each v with a finite
set D_v, and constraints C over V, `cases(V, C)` is the set of assignments a,
with each a(v) ∈ D_v, that satisfy C. `Γ, V = a` is Γ with the facts
v − a(v) = 0 for v ∈ V.

#### Split

```
  Γ, c = 0 ⊢ φ      Γ, c ≠ 0 ⊢ φ
  ──────────────────────────────
  Γ ⊢ φ
```

Sound: every model has c = 0 or c ≠ 0. *Example:* m ≔ (y = 0 ? 0 : 1), and φ
is m·y − y = 0. Where y = 0, CaseZero gives m = 0, and φ becomes −y = 0,
which holds; where y ≠ 0, CaseNonzero gives m = 1, and φ becomes y − y = 0.

#### Cases

```
  C      v ∈ D_v (each v ∈ V)      Γ, V = a ⊢ φ (each a ∈ cases(V, C))
  ────────────────────────────────────────────────────────────────────
  Γ ⊢ φ
```

Sound: every model of the premises agrees on V with one case. *Examples:*
- x, y ∈ {0, 1, 2} and x·y − 4 = 0 have the one case (2, 2), so φ can be
  x ∈ {2}.
- f₀, …, f₃ ∈ {0, 1, 2} with f₀ + f₁ + f₂ + f₃/2 − 1 = 0 have four cases, one
  fᵢ nonzero in each. φ is 2·f₀f₂ + f₁f₂ + 2·f₁f₃ + 3·f₂f₃ = 0, which holds
  in every one.
- s ∈ {0, 1, 2}, r ∈ [0, 10] and u − r − s² = 0. In the case s = v the
  constraint becomes u − r − v² = 0. Interval and Reduce give
  r + v² ∈ [v², 10 + v²], and Rewrite with the constraint gives
  u ∈ [v², 10 + v²]. So φ can be u ∈ [0, 14], which holds in every case.

#### OneHotSelect

```
  onehot(x₁, …, xₙ)      c₀ + w₁·x₁ + ⋯ + wₙ·xₙ = 0      wᵢ ≠ −c₀
  ───────────────────────────────────────────────────────────────
  xᵢ ∈ {0}
```

wᵢ is 0 for a member not in the constraint. Sound: the member xⱼ that is 1
turns the constraint into c₀ + wⱼ = 0, so xᵢ is not that member. *Example:*
with onehot(a, b, c), b + 2c − 2 = 0 gives a, b ∈ {0}, and OneHotLast gives
c ∈ {1}.

#### OneHotLast

```
  onehot(x₁, …, xₙ)      xᵢ ∈ {0} (each i ≠ j)
  ────────────────────────────────────────────
  xⱼ ∈ {1}
```

# Part B. The solver

## B1. The state

The solver's state is `S ∥ P`. **P** is the list of pending equations
`x = t`: the caller's, and the solver's own proposals. They become facts only
when Accept checks them. **S**, the store, is a record with seven parts, one
for each kind of record:

| Part | A record | Stands for |
|---|---|---|
| `cons`: constraints | e | e = 0 |
| `acc`: accepted equations | x ↦ t | x − t = 0 |
| `range`: ranges | x ↦ [lo, hi] | lo ≤ x ≤ hi |
| `set`: finite sets | x ↦ D | x ∈ D |
| `nz`: the non-zero index | e | e ≠ 0 |
| `groups`: sum-to-one groups | (x₁, …, xₙ) | onehot(x₁, …, xₙ) |
| `gates`: gated ranges | (g, e, lo, hi) | g ≠ 0 ⇒ lo ≤ e ≤ hi |

`cons_S`, `acc_S`, `range_S`, `set_S`, `nz_S`, `groups_S` and `gates_S` are
the parts of S. acc, range and set map variables to records: `acc_S(x)` and
`set_S(x)` are x's records, for x in `dom(acc_S)` and `dom(set_S)`, and
`range_S(x)` is x's range, or [0, p − 1] (FullRange) if S has none. x is
*replaced* when
x ∈ dom(acc_S); queries then have acc_S(x) in place of x. If x has a set,
range_S(x) is its least range. x's *domain* is its range and its finite set.
`S ⊢ φ` means the rules derive φ from the facts of S.

**Start.** The solver starts from `S₀ ∥ P₀`. S₀ holds the caller's facts; a
range lo ≤ e ≤ hi of an expression e is held as r − e = 0 and lo ≤ r ≤ hi,
for a new internal name r, as Name (B2) does. P₀ holds the caller's
equations. Facts that the caller adds later count as if they had been in S₀,
since derivations are monotone (A1).

**Invariant.** Every record carries a derivation of its fact by the rules of
Part A. Its leaves are the caller's facts, the definitions r − e = 0 of
internal names, and, while a query runs, the query's definitions and the
assumption of the fork it runs in. A transition builds the derivation of each
record it writes from the derivations of the records it reads, by the rules
on its arrow (B2). So every transition keeps the invariant, and the order in
which transitions run affects only what is found, and at what cost.

**Answers.** A query asks a goal q: e = 0, e ∈ [0, h], or AnyOf(G₁, …, Gₖ)
of such goals; a list of goals that must all hold is AnyOf with one option.
The answer is Implied only when the solver finds a derivation
of q from S, by the checks of B3, and Unknown otherwise. Unknown does not
mean that q cannot be derived: from x ∈ [0, 1], Cases derives
AnyOf(x = 0, x = 1), with a different option in each case, but the solver
tries the options one at a time, proves neither, and answers Unknown. A goal
never mentions an internal name, so Define (A4) removes the definitions of
internal names from q's derivation, the newest first. An Implied q therefore
holds in every model of the caller's facts, extended by values for the
query's variables that satisfy its definitions.

## B2. Transitions

A transition is written `S ∥ P =[ρ₁, …, ρₖ]⟹ S′ ∥ P′`, with the condition for
it on the lines below. The arrow lists the Part A rules that the transition
applies, in the order they apply; a rule may apply more than once, as Rewrite
does once for each record it rewrites. The derivation they build is the one
the new record carries. Most arrows name their rules. Narrow and Accept search
for theirs: their arrows begin with ρ₁, …, ρₖ, the condition says what these
rules derive, and a *where* line says which rules they come from. *S gives φ*
means that the rules on the arrow, applied to records of S, conclude φ.
Arrows leave out FullRange and NonzeroConst, which have no premises, and the
Match or NonzeroMul step that Scaling (B3) can add. A transition with no rules
on its arrow stores no fact.

S′ is written as an update of S, part by part:
- `S[range(x) ≔ I]` is S with x's range set to I, and likewise for set(x) and
  acc(x).
- `S[nz ≔ nz_S ∪ {G}]` is S with the record G added to nz, and likewise for
  cons and groups.
- `S[x ≔ t]` is S with t in place of x in every polynomial of cons, acc, nz
  and gates. Rewrite with x − t = 0 gives each changed record its
  derivation. Ranges, sets and groups belong to variables, and stay.
- Updates in one bracket apply together, and the parts that an update does
  not name stay as they are.

`P[x ≔ t]` is P with t in place of x in each pending equation, and
`P, (x = t)` is P with the equation x = t added. A range [lo, hi] of x *met
with x's domain* is [max(lo, lo′), min(hi, hi′)], for range_S(x) = [lo′, hi′]
(Meet). A finite set D of x met with x's domain is D ∩ set_S(x) (MeetSet; D
itself if x has no set), without its values outside range_S(x) (Filter). A
transition applies only if it changes the state.

#### Name · `_declare_name`

```
  S ∥ P  =[ρ₁, …, ρₖ, OpenGate, Rewrite]⟹
                    S[cons ≔ cons_S ∪ {r − e}, range(r) ≔ [lo, hi]] ∥ P
  if (g, e, lo, hi) ∈ gates_S, ρ₁, …, ρₖ derive g ≠ 0 from records of S, e is
     neither a variable nor a constant and has no name yet, and r is a new
     internal name
  where ρ₁, …, ρₖ are as for OpenGate in the lists of Narrow

  S ∥ P  =[Rewrite, Rewrite]⟹
                    S[cons ≔ cons_S ∪ {r − e}, range(r) ≔ range_S(x)] ∥ P
  if acc_S(x) = e, e is affine but neither a variable nor of the form
     ±y + b, e has no name yet, and r is a new internal name
```

The store keeps domains of variables only, so a range of a polynomial e goes
onto a new name r for e. In the first line, OpenGate gives lo ≤ e ≤ hi. In the
second, x is replaced by e (Transfer), and Rewrite with x − e = 0 gives e the
range of x. The record r − e is a new leaf, a definition, and Rewrite with it
moves the range onto r. Every model extends by r ≔ e, and Define (A4) removes
the definition from an answer's derivation. If x has a finite set, the second
line also sets set(r) ≔ set_S(x). When e is a variable, its range comes by
Narrow (OpenGate in its lists); a constant e stores nothing; and when e
already has a name r, Narrow moves the range onto r, by the same rules and
Rewrite with r − e = 0. *Examples:*
- The gate m ≠ 0 ⇒ v − 1 ∈ [0, 255], once m is replaced by 1, gives
  r − v + 1 = 0 and r ∈ [0, 255].
- x ∈ [0, 255] and x ↦ a + 256·b give r − a − 256·b = 0 and r ∈ [0, 255].

#### Narrow · `_narrow_domain`

```
  S ∥ P  =[ρ₁, …, ρₖ, Meet]⟹  S[range(x) ≔ I] ∥ P
  if ρ₁, …, ρₖ derive lo ≤ x ≤ hi from records of S, x ∉ dom(set_S), I is
     [lo, hi] met with x's domain, and I is not empty and smaller than
     range_S(x)
  where each ρᵢ ∈ {Match, NonzeroMul, Rewrite, Interval, IntervalGroup,
     ExactZero, Reduce, IntBound, OpenGate, ExcludeLow, ExcludeHigh, Cases,
     Zero, NoWrap, Cancel, NonzeroInterval, Meet, Weaken}

  S ∥ P  =[ρ₁, …, ρₖ, Filter, Hull]⟹  S[set(x) ≔ D′, range(x) ≔ I] ∥ P
  if ρ₁, …, ρₖ derive lo ≤ x ≤ hi from records of S, x ∈ dom(set_S),
     D′ = {v ∈ set_S(x) : lo ≤ v ≤ hi}, D′ is not empty and smaller than
     set_S(x), and I = [min D′, max D′]
  where ρ₁, …, ρₖ are as in the first line

  S ∥ P  =[ρ₁, …, ρₖ, MeetSet, Filter, Hull]⟹
                                    S[set(x) ≔ D′, range(x) ≔ I] ∥ P
  if ρ₁, …, ρₖ derive x ∈ D from records of S, D′ is D met with x's domain,
     D′ is not empty and smaller than set_S(x) (or x ∉ dom(set_S)), and
     I = [min D′, max D′]
  where each ρᵢ ∈ {NonzeroMul, Interval, IntervalGroup, ExactZero,
     NonzeroInterval, Cancel, NoWrap, Roots, IntBoundGroup, OneHotSelect,
     OneHotLast, ExcludeRoot, Cases, Enumerate, Rewrite}
```

A range of x is kept as x's set's least range, so a range derived for x with a
set narrows the set first (the second line). *Examples:*
- With range_S(x) = [0, 255], x ∈ [0, 300] changes nothing.
- With set_S(x) = {0, 1, 2}, x ∈ [1, 5] gives the set {1, 2} and the range
  [1, 2].
- With range_S(x) = [0, 255], x ∈ {1, 2, 300} gives the set {1, 2} and the
  range [1, 2].

A conclusion e = 0 is never stored by itself: Cancel's F feeds Roots, whose
finite set comes here, and any other e = 0 is derived again when a goal asks
for it. An empty result means the premises contradict each other
(Contradictions).

**The lists ρ₁, …, ρₖ.** The solver uses the lists below, with the code that
applies each. For a range of x:
- Interval, ExactZero, IntBound (`_rule_ib`, `_narrow_term`): from a linear
  constraint whose variables all have ranges, and whose integer range lies
  inside (−p, p) for some k in K(e) (B3), as ExactZero needs. IntervalGroup
  joins Interval when the constraint holds members of a group. A constraint
  whose integer range lies elsewhere gives no range this way.
- Match, Interval, Reduce, Rewrite (`_rule_ib_open`, `_open_end_range`): from
  a linear constraint c·x + e′ = 0 that mentions an internal name and whose
  only unranged variable is x. Match gives x − t = 0, Interval and Reduce
  give a range of t, and Rewrite moves it onto x. IntervalGroup joins
  Interval when t holds members of a group. Nothing follows when t's integer
  range is not inside [0, p), as Reduce needs (A7).
- OpenGate (`_rule_gr`): from a gate (g, x, lo, hi), once g ≠ 0 is derived.
  When g is a nonzero constant, as it can become once its variables are
  replaced, g ≠ 0 is NonzeroConst, and the list is OpenGate alone. Otherwise
  the cheap check (B3) derives g − 1 = 0. If g − 1 ≡ c·(y − t) for a nonzero
  constant c and a variable y ∉ vars(t), Match gives y − t = 0, and Rewrite
  with it turns 1 ≠ 0 (NonzeroConst) into g ≠ 0. The list is the cheap
  check's rules, then Match, Rewrite and OpenGate. A gate whose g − 1 has no
  such y stays closed. *Example:* from m₁ + m₂ − 1 = 0, Match gives
  m₁ − (1 − m₂) = 0 and Rewrite gives m₁ + m₂ ≠ 0, so the gate
  m₁ + m₂ ≠ 0 ⇒ x ∈ [0, 255] gives x ∈ [0, 255].
- NonzeroMul, ExcludeLow, or NonzeroMul, ExcludeHigh
  (`_narrow_by_nonzero`): in a fork, from an index entry a·x + b ≠ 0 whose
  root −b/a is an end of x's range.
- Cases (`_rule_h_var`): for an unranged x, when a caller's equation is
  rejected; the equation is then checked again. In each case, Rewrite puts
  in the case's values, the open end's rules (Match, Interval, Reduce,
  Rewrite) give x a range, Meet joins the ranges of several constraints, and
  Weaken widens the result to the range over all cases.
- OpenGate, Rewrite, or Rewrite, Rewrite (`_rule_gr`, `_rule_rt`): for a
  name r of e, from a gate on e or from acc_S(x) = e, as in Name; the last
  Rewrite, with r − e = 0, moves the range onto r.

For a finite set of x:
- Roots (`_rule_d`, `_rule_o`): from a constraint in x alone, such as a
  group's sum x − 1 = 0 with one member.
- Cancel, Roots (`_rule_nz_prime`, `_rule_d_nonzero`, `_narrow_to_roots`):
  from a constraint F·G₁⋯Gₘ = 0 whose Gᵢ are known nonzero (B3). Before
  Cancel, NonzeroMul, or Interval and NonzeroInterval, give each Gᵢ ≠ 0
  that is not a constant.
- Interval, NoWrap, Roots (`_rule_s_pins`, `_rule_o`): from a constraint
  whose variables all have ranges, by NoWrap with G = 1, such as a sum
  x₁ + ⋯ + xₙ = 0 of variables in [0, 1].
- Interval, IntervalGroup, ExactZero, IntBoundGroup (`_rule_ib`): from a
  constraint with two or more members of a group, under the same condition as
  IntBound.
- OneHotSelect (`_rule_o_selector`): from a constraint over a group's
  members.
- OneHotLast (`_rule_o_selector`, `_rule_ib`): once OneHotSelect or
  IntBoundGroup leaves one member.
- NonzeroMul, ExcludeRoot (`_narrow_by_nonzero`): in a fork, from an index
  entry a·x + b ≠ 0 whose root is in x's set.
- Cases (`_rule_c`): x ∈ {v}, when a caller's equation is rejected; the
  equation is then checked again. In each case, Roots on the case's
  x − v = 0 gives x ∈ {v}.
- Rewrite, Rewrite (`_rule_rt`): for a name r of acc_S(x), x's set moves
  onto r, as in Name.

#### Fix · `_substitute_pins`

```
  S ∥ P  =[Pin, Rewrite]⟹  S[x ≔ v][acc(x) ≔ v] ∥ P[x ≔ v]
  if set_S(x) = {v}, and x ∉ dom(acc_S)

  S ∥ P  =[Enumerate, Pin, Rewrite]⟹  S[x ≔ v][acc(x) ≔ v] ∥ P[x ≔ v]
  if range_S(x) = [v, v], x ∉ dom(set_S), and x ∉ dom(acc_S)
```

Pin gives x − v = 0, which acc keeps as x ↦ v, and Rewrite with it puts v in
place of x in every other record and pending equation. *Example:* step 2 of
the run in B4.

#### Index · `_rule_nz_prime`

```
  S ∥ P  =[Interval, NonzeroInterval]⟹  S[nz ≔ nz_S ∪ {G}] ∥ P
  if S gives G ≠ 0, G is a factor of a polynomial in cons_S, and G ∉ nz_S
```

*Example:* in (a − f)·(f + 256 − a) = 0 with a, f ∈ [0, 255], Interval gives
1 ≤ N(f + 256 − a) ≤ 511, so NonzeroInterval gives f + 256 − a ≠ 0, which
enters the index.

#### Group · `_rule_o`

```
  S ∥ P  =[Weaken, OneHotSum]⟹  S[groups ≔ groups_S ∪ {(x₁, …, xₙ)}] ∥ P
  if S gives onehot(x₁, …, xₙ), and (x₁, …, xₙ) ∉ groups_S
```

OneHotSum reads a constraint x₁ + ⋯ + xₙ − 1 = 0 over variables in [0, 1];
Weaken first widens to [0, 1] a member's range that is narrower. *Example:*
a + b + c − 1 = 0 with a, b, c ∈ [0, 1] adds the group (a, b, c). When the sum
is 0 instead, the same code gives each xᵢ ∈ {0} by Narrow, with NoWrap and
Roots.

#### Propose · `_nz_proposals`

```
  S ∥ P  ⟹  S ∥ P, (x = −t/c)
  if F·G₁⋯Gₘ ∈ cons_S, each Gᵢ is known nonzero (B3), F ≡ c·x + t, c ≠ 0,
     and x ∉ vars(t)
```

*Example:* (a − f)·(f + 256 − a) = 0 with a, f ∈ [0, 255] proposes f = a.

#### ProposeSquare · `_square_equations`

```
  S ∥ P  ⟹  S ∥ P, (x = −t/w)
  if e ∈ cons_S, e ≡ Σ cᵢ·aᵢ + Σ dₖ·Lₖ², and some Lₖ ≡ w·x + t has two or
     more variables
```

A proposal is not a fact, so its arrow has no rules: Accept checks it.

#### Accept · `_check_solved`

```
  S ∥ P, (x = t)  =[ρ₁, …, ρₖ, Rewrite]⟹  S[x ≔ t][acc(x) ≔ t] ∥ P[x ≔ t]
  if ρ₁, …, ρₖ derive x − t = 0 from records of S, x ∉ dom(acc_S), and
     x ∉ vars(t)
  where ρ₁, …, ρₖ are found by the checks of B3
```

ρ₁, …, ρₖ are found before x ↦ t is added: afterwards x − t would become
t − t, which is 0 whether or not the equation holds. Rewrite with x − t = 0 then
puts t in place of x in every other record and pending equation. If x was
replaced earlier, by acc_S(x) = t′, the equation becomes t′ = t: it is asked
as the query t′ − t = 0 and adds nothing. An equation that S does not derive
stays in P, and is checked again when a record it depends on changes.

#### Transfer · `_rule_rt`

```
  S ∥ P  =[Interval, ExactZero, IntBound, Meet]⟹  S[range(y) ≔ I] ∥ P
  if acc_S(x) = t, t ≡ a·y + b with a = ±1, S gives lo ≤ y ≤ hi from
     x − t = 0, range_S(x) and 0 ≤ y ≤ p − 1 (FullRange), I is [lo, hi]
     met with y's domain, and I is not empty and smaller than range_S(y)

  S ∥ P  =[Rewrite, Invert, MeetSet, Filter, Hull]⟹
                                      S[set(y) ≔ D′, range(y) ≔ I] ∥ P
  if acc_S(x) = t, t ≡ a·y + b with a = ±1, D′ is a⁻¹·(set_S(x) − b) met
     with y's domain, D′ is not empty and smaller than set_S(y) (or
     y ∉ dom(set_S)), and I = [min D′, max D′]
```

Once x is replaced, no constraint mentions it and no rule would use its domain
again, so the domain moves onto t at once. Invert's code is `_rt_move`. With
a = 1, Scaling (B3) by −1 gives y the positive coefficient that IntBound
needs. The first line reads only x's range, not y's. For any other affine t,
the second line of Name applies. That includes a·y + b with a ≠ ±1: a range
of y alone would lose which values of y fit, while r − a·y − b = 0 with r's
domain keeps them. *Examples:*
- x ∈ [0, 255] and x ↦ 300 − y give y ∈ [45, 300].
- x ∈ {0, 1, 2} and x ↦ y + 5 give y ∈ {p − 5, p − 4, p − 3}.
- x ∈ [0, 255] and x ↦ y + 3 give nothing, even when y has a range of its
  own: from x's range alone, y could also be p − 3, p − 2 or p − 1.
- x ∈ [0, 255] and x ↦ a + 256·b give r − a − 256·b = 0 with r ∈ [0, 255],
  by Name.

#### Fork · `_assuming`

Split and Cases have premises Γ, ψ ⊢ φ, where ψ is c = 0, c ≠ 0 or V = a.
The solver proves one in a fork: a new state `S_ψ ∥ ∅`. S_ψ copies from S
the constraints near the goal, the accepted equations, domains and gated
ranges they mention, and the non-zero index, and adds ψ: c to cons for
c = 0, c to nz for c ≠ 0, and v − a(v) to cons for each of the goal's own
variables v of V. ψ is a leaf of the derivations made in the fork, and Split
or Cases discharges it. The transitions run in the fork, which then answers
φ; its records are then discarded.

Copying only part of S, or fixing only some of V, is sound because
derivations are monotone (A1). Forks nest to a fixed depth.

**Contradictions.** EmptySet, EmptyRange and Conflict derive ⊥, and ExFalso
gives every goal from ⊥. The solver uses only Conflict, in two places: when a
goal with a Case definition is asked, and in a fork of Cases. If S ⊢ e = 0 for
an entry e of the non-zero index, the goal is Implied; in a fork for c ≠ 0 that
derives c = 0, this closes the branch, since no model reaches it. The solver
does not use any other contradiction (an empty domain, a one-hot group none of
whose members can be 1, constraints with no case, a product all of whose
factors are nonzero): it drops the update, and the domain stays as it was.

## B3. Answering a query

A rule answers a query when its conclusion is the goal; its premises are then
asked in turn. The **cheap check** of a goal e = 0 tries Zero, Match, NoWrap
and Cancel; the **full check** then tries SumSplit, splitting a factor of the
goal as the query writes it, and Cases. A factor G is **known nonzero** if it
is a nonzero constant, is in nz_S, or NonzeroInterval gives G ≠ 0. The checks
read a goal's polynomials with acc_S put in; a premise found for a polynomial
so read is turned back into the polynomial as the goal writes it by Rewrite,
and by Match where it was scaled.

**Scaling.** The rules of A7 use the signed values of a constraint's
coefficients, but a constraint may be stored scaled, so that a coefficient is
a large field element. 2⁻¹·x − y = 0 says x = 2y, but 2⁻¹ = (p + 1)/2 has
signed value about −p/2: with x, y ∈ [0, 255], Interval gives the constraint
an integer range reaching far below −p, and ExactZero does not apply. So the
solver also tries k·e for each k in K(e): 1, −1, and the inverse of each
coefficient of e. Match gives k·e = 0 from e = 0, and NonzeroMul, with the
constant k⁻¹, gives G ≠ 0 from k·G ≠ 0. Here 2·e = x − 2y has
−510 ≤ N(2·e) ≤ 255.

The table lists the rules that answer a query, with the code that applies
each. The rules that update the store are on the arrows of B2.

| Rule | Answers | Its premises come from |
|---|---|---|
| Zero, Match `_rule_n` | e = 0 | e′ = 0: a constraint |
| NonzeroMul `_nonzero_keys` | G ≠ 0, when another rule needs it as a premise | an index entry, and a nonzero constant |
| SumSplit `_rule_l` | e = 0, a product as the query writes it | each G·tᵢ = 0: the cheap check |
| Rewrite `_apply_solved` | every goal: first for each definition f ≔ t of the query, whose t may mention replaced variables, then for each x ∈ dom(acc_S) | f − t = 0; x − acc_S(x) = 0 |
| Cancel `_rule_nz` | e = 0, when a constraint is F·G₁⋯Gₘ = 0 and e ≡ c·F | each Gᵢ known nonzero |
| NonzeroInterval `_nonzero_by_interval` | G ≠ 0, inside Cancel | Interval |
| NoWrap `_rule_s` | G·T = 0 | a constraint, domains; Interval for each Lₖ |
| Interval, Reduce, Rewrite, Weaken `bounded` | e ∈ [0, h]: Interval, then Reduce, then Rewrite back to e as the goal writes it, then Weaken; a variable with no range gives nothing | domains |
| UnitCancel `_rule_u` | a goal with an inverse | d ≠ 0: an index entry, or NonzeroConst when d reads as a constant; q′ = 0: the cheap check, then Cases |
| CaseZero, CaseNonzero `_rule_i` | a goal with a Case definition | c = 0: the cheap check; c ≠ 0: a nonzero constant or an index entry |
| Split `_rule_i_split` | a goal with a Case definition whose c is neither known 0 nor known nonzero | two forks |
| Cases `_rule_qc` `_qc_fork` | e = 0, in the full check | each case: q with the case's values put in is 0, or the cheap check proves it, or it does so in a fork that fixes the goal's own variables of V |
| AnyOf `_any_of` | AnyOf | the lists Gᵢ in order, each goal asked as a query |
| Conflict, ExFalso `_nonzero_contradicted` | every goal, see Contradictions (B2) | an index entry |
| Define | every Implied goal whose derivation uses an internal name | the name's record r − e |

## B4. A run

The caller gives 3·x − 6 = 0, y + z − 100·x − 100 = 0 and 0 ≤ y ≤ 255, and
the equation y = 100·x + 100 − z. Each row is one transition, with the rules
on its arrow.

| | Transition | Rules on the arrow | What happens |
|---|---|---|---|
| 1 | Narrow | Roots, Filter, Hull | 3·x − 6 ≡ 3·(x − 2) gives x ∈ {2}; x's set becomes {2}, and its range [2, 2] |
| 2 | Fix | Pin, Rewrite | x − 2 = 0 is stored as x ↦ 2. The constraint becomes y + z − 300 = 0, and the pending equation y = 300 − z |
| 3 | Accept | Match, Rewrite | Match, with c = 1, gives y − (300 − z) = 0 from the constraint, and y ↦ 300 − z is stored |
| 4 | Transfer | Interval, ExactZero, IntBound, Meet | With z unranged, −300 ≤ N(y + z − 300) ≤ p − 46, so N(y + z − 300) = 0, and z ∈ [45, 300]. z's range becomes [45, 300] |
