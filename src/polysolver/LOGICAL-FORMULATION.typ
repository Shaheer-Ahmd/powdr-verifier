// PolySolver: the rules as a calculus.
// The typeset version of LOGICAL-FORMULATION.md; the two say the same thing.
// Build: typst compile src/polysolver/LOGICAL-FORMULATION.typ

#set document(title: "PolySolver: the rules as a calculus")
#set page(paper: "a4", margin: (x: 2.3cm, y: 2.4cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt)
#set par(justify: true)
#set heading(numbering: "1.1")
#show heading: set block(above: 1.5em, below: 0.9em)
#show raw: set text(font: "DejaVu Sans Mono", size: 8.5pt)
#set table(stroke: 0.5pt + luma(170), inset: (x: 6pt, y: 5pt))
#show table: set par(justify: false)

// ------------------------------------------------------------------ notation

#let lo = math.italic("lo")
#let hi = math.italic("hi")
#let vars = math.op("vars")
#let dom = math.op("dom")
#let ival = math.op("ival")
#let onehot = math.op("onehot")
// The change "add a fact": a plus with a gap after it.
#let add = $+ med$

// A family tag, as ‹EQ›.
#let fam(name) = text(fill: luma(70))[‹#name›]

// A rule: the facts read and the side condition above a bar, the change (or the goal)
// below it, and the rule's name and family to the right of the bar.
#let rule(name, family: none, premises: (), side: none, conclusion) = context {
  let parts = premises
  if side != none { parts.push([\[#h(0.3em)#side#h(0.3em)\]]) }
  let top = if parts.len() == 0 { [] } else { parts.join(h(2.2em)) }
  let w = calc.max(measure(top).width, measure(conclusion).width) + 1.4em
  let label = if family == none { smallcaps(name) } else [#smallcaps(name)#h(0.4em)#fam(family)]
  block(breakable: false, above: 1.3em, below: 1.3em, width: 100%, align(center, grid(
    columns: (w, auto),
    column-gutter: 0.6em,
    row-gutter: 0.45em,
    align: (center + bottom, left + horizon),
    top, [],
    line(length: w, stroke: 0.6pt), label,
    conclusion, [],
  )))
}

// One step of a run: the rule, the change, and the side-condition data.
#let run(start, ..steps) = block(breakable: false, inset: (left: 1em), grid(
  columns: (auto, auto, auto, 1fr),
  column-gutter: 0.9em,
  row-gutter: 0.7em,
  [], grid.cell(colspan: 3, start),
  ..steps.pos().map(((name, change, data)) => (
    $==>$, smallcaps(name), change, text(fill: luma(70), data),
  )).flatten(),
))

// ------------------------------------------------------------------ title

#align(center)[
  #text(size: 17pt, weight: "bold")[PolySolver: the rules as a calculus]
  #v(0.2em)
  #text(fill: luma(80))[the basic rules · code as of commit `e21687b`]
]
#v(1em)

PolySolver answers one kind of question: does a goal hold in every model of the store? This
document writes every rule in one notation. Above a bar are the store facts the rule reads, in
brackets is what it checks, and below the bar is how it changes the store, or which goal it
proves. Everything about _when_ a rule runs is kept apart, in the strategy (§6).

The notation follows three rule calculi: the finite-field-to-bitvector calculus of Pertseva,
Robert, Barrett and Parker (2026), the constant-array calculus of Preiner, Niemetz and Barrett
(2026), and Abstract DPLL (Nieuwenhuis, Oliveras and Tinelli, 2004).

*Status.* This version has the basic rules: inputs, domains, accepted equations, roots of a
constraint in one variable, and the simplest queries. The other rules will be added in this
notation once the notation is agreed (§9 lists them). `LOGICAL-FORMULATION.md` says the same
thing in plain text.

= Models and the store

*Model.* An assignment of a value in $FF_p$ to every variable that satisfies the caller's
constraints and ranges.

*State.* $S parallel P$, or $bot$.
- $S$, the store: a set of facts.
- $P$, the pending equations $x = t$: proposed, and not yet facts.
- $bot$: the store has no model.

*Facts.* The shape of a fact says which part of the store holds it.

#align(center, table(
  columns: 3,
  align: (left, left, left),
  table.header([*Fact*], [*Store part*], [*Meaning*]),
  $e = 0$, [algebraic constraint], [the polynomial $e$ is 0],
  $x |-> t$, [accepted equation], [$x = t$, and $x$ is replaced by $t$ everywhere],
  $lo <= x <= hi$, [range], [on $x$'s representative $⟦x⟧$ in $[0, p)$],
  $x in {a, b, dots}$, [finite set], [$x$ is one of the values],
  $e != 0$, [`non_zero_index`], [the polynomial $e$ is not 0],
  $onehot(x_1, dots, x_n)$, [`sum_to_one_group`], [$x_1 + dots + x_n = 1$, every $x_i$ in $[0, 1]$],
  $f := n \/ d$, [Quotient], [$f = n\/d$ if $d != 0$, and 0 if $d = 0$ (as in Lean)],
  $f := (c = 0 ? a : b)$, [Case], [$f = a$ if $c = 0$, and $b$ otherwise],
))

The last four appear only in rules not yet converted (§9). Quotient and Case are definitions
that a query brings with it.

*Domains.* $dom(x)$ is the intersection of $x$'s range and set facts. It is the set of values
$x$ may take. Adding $lo <= x <= hi$ or $x in V$ narrows it (the old Meet). A set's least and
greatest values bound its range (Hull).

*Rewriting.* Adding $x |-> t$ also rewrites $S$: $x$ is replaced by $t$ in every algebraic
constraint, and in the right side of every accepted equation. Pending equations and queries
are read through the accepted equations too. $x$'s own range and set facts stay with $x$;
§4.3 moves them onto $t$.

*Invariant.* Every model satisfies every fact in $S$. Every store rule keeps this true, so the
rules may run in any order, and as often as wanted. The order changes what is found and what
it costs, never whether an answer is right.

*Tags.* Every fact carries the tags of what it rests on. A fact a rule writes rests on the
facts that rule read. Verdicts report the tags, so every answer names what it used. The rules
below leave tags out.

= How a rule is written

A *store rule* changes $S$ or $P$:

#rule("Name", family: "family", premises: ([facts read],), side: [side condition], [change])

The change is one of:
- $add phi$: add the fact $phi$ to $S$ (adding $x |-> t$ also rewrites $S$, §1);
- $P := dots$: change the pending equations;
- $bot$: the store has no model.

A *query rule* proves a goal, and changes nothing:

#rule("Name", family: "family", premises: ([facts read, #h(0.3em) $S tack.r$ subgoals],),
  side: [side condition], $S tack.r "goal"$)

A goal is $e = 0$, or $e <= h$ (on $⟦e⟧$). $S tack.r phi$ reads "$phi$ holds in every model
of $S$".

*Conventions.*
+ A premise without $tack.r$ is a fact in $S$. A premise $S tack.r phi$ is a goal that the
  query rules prove.
+ A side condition is about constants, polynomials and integer intervals only, never about a
  model. It is computed, and its data (a factorization, an interval) is what a check of the
  step would need.
+ A store rule applies only if its change is new. $add lo <= x <= hi$ applies only if it narrows
  $dom(x)$. $S$ is _saturated_ when no store rule applies.
+ A rule holds no policy. When it is tried, in what order, and with what caps, is strategy
  (§6).
+ $bot$ is an outcome. What is done with it is strategy too.
+ ‹family› names the lemma the rule is an instance of (below).

*Notation.*
- $e equiv e'$: equal as polynomials over $FF_p$, after expanding.
- $⟦e⟧$: the representative of $e$'s value, in $[0, p)$.
- The _signed reading_ of a constant $c$ is the integer in $(-p\/2, p\/2)$ that is congruent
  to $c$.
- $vars(e)$: the variables of $e$.
- $ival(e)$: for an affine $e = c_0 + sum c_i x_i$ whose variables all have ranges, the
  interval of the integer $c_0 + sum c_i ⟦x_i⟧$ over those ranges, with every $c$ read signed.

*Families.* Each family is one lemma, and each rule is an instance of one.

#block(breakable: false, table(
  columns: (auto, 1.5fr, 1fr),
  table.header([*Family*], [*Lemma*], [*Rules so far*]),
  [#fam("EQ") equality], [equals may replace equals; two facts about $x$ hold together],
    [Pin, Accept, NameRange, Zero, Match, SumSplit],
  [#fam("ZD") no zero divisors], [$a b = 0$ gives $a = 0$ or $b = 0$, in $FF_p$], [Roots],
  [#fam("NW") no wrap], [an integer reading $n$ of $e$ is congruent to $e$ mod $p$, so if $n$
    lies in $[0, p)$ then $n = ⟦e⟧$], [Shift, Mirror, BoundQuery],
  [#fam("CC") case cover], [every model lies in one of the cases], [none yet (the case splits, §9)],
  [#fam("IN") input], [the caller vouches for the fact, and a fresh name removes no model],
    [Constraint, Range, RangeOf],
))

= Inputs

The caller's facts define the models, so an input rule reads nothing.

#grid(columns: (1fr, 1fr), align: horizon,
  rule("Constraint", family: "IN", $add e = 0$),
  rule("Range", family: "IN", side: $0 <= lo <= hi < p$, $add lo <= x <= hi$),
)

#rule("RangeOf", family: "IN", side: [$e$ is not a variable, #h(0.4em) $r$ fresh],
  $add r - e = 0, quad lo <= r <= hi$)

RangeOf is the caller's fact $lo <= e <= hi$ about an expression $e$. The constraint
$r - e = 0$ only defines $r$: every model extends by $r := e$, so it removes no model. Other
rules read the pair like any constraint and range.
- *Example:* $lo <= x + 2y <= hi$ becomes $r - x - 2y = 0$, with $lo <= r <= hi$.

= Store rules

== Domains

#grid(columns: (1fr, 1fr), align: horizon,
  rule("Empty", side: $dom(x) = emptyset$, $bot$),
  rule("Pin", family: "EQ", side: $dom(x) = {v}$, $add x |-> v$),
)

- *Empty:* two facts about $x$ that no value satisfies. The store has no model.
- *Pin* (was Collapse): $x$ has one value left, so it is replaced by that value everywhere.

== Roots (was D)

#rule("Roots", family: "ZD", premises: ($e = 0$,),
  side: [$vars(e) = {x}$, #h(0.4em) $e equiv c dot (a_1 x + b_1) dots.c (a_m x + b_m)$,
    #h(0.4em) $c, a_j != 0$],
  $add x in {-b_1\/a_1, dots, -b_m\/a_m}$)

- *Why it's sound:* $c != 0$, and $FF_p$ has no zero divisors, so some factor $a_j x + b_j$
  is 0.
- *Examples:* $x (x - 1)(x - 2) = 0$ gives $x in {0, 1, 2}$. $3x - 6 = 0$ gives $x in {2}$,
  and then Pin adds $x |-> 2$.
- *Later:* the same rule over several variables, once the factors known to be nonzero are
  dropped (the nonzero-factor rules, §9).

== Accepted equations

#rule("Accept", family: "EQ",
  premises: ($(x = t) in P$, $S tack.r x - t = 0$),
  side: [$x$ is not replaced yet, #h(0.4em) $x in.not vars(t)$],
  $add x |-> t #h(3em) P := P without (x = t)$)

- *Was* I4. A pending equation enters $S$ only once the query rules prove it.
- *Already replaced:* if $x$ was replaced earlier, by $x |-> t'$, the equation reads
  $t' = t$. It is answered as the query $t' - t = 0$ and adds nothing. So does an equation
  whose $t$ reads as $x$.

Once $x$ is replaced, no constraint mentions it, and no rule would read its domain again.
Three rules move the domain onto $t$:

#rule("Shift", family: "NW", premises: ($x |-> y + b$, $dom(x) = D$),
  side: [$D - b$ stays in $[0, p)$], $add y in D - b$)

#rule("Mirror", family: "NW", premises: ($x |-> b - y$, $dom(x) = D$),
  side: [$b - D$ stays in $[0, p)$], $add y in b - D$)

#rule("NameRange", family: "EQ", premises: ($x |-> t$, $dom(x) = D$),
  side: [$t$ affine, not $y + b$ or $b - y$; #h(0.4em) $r$ fresh],
  $add r - t = 0, quad r in D$)

- *Was* RT.
- *$D - b$:* for a set, subtract $b$ from each value; a set always stays in $[0, p)$. For a
  range $[lo, hi]$, it is $[lo - b, hi - b]$, with $b$ read signed, and it must stay within
  $[0, p)$. $b - D$ is the same with $b - hi$ and $b - lo$.
- *Why it's sound:* $x = t$ and $x in D$ hold in every model, so $t in D$. For a range, $y$'s
  integer reading $⟦x⟧ - b$ lies in $[0, p)$, so it is $⟦y⟧$ (#fam("NW")). NameRange's $r$ is
  a fresh name, as in RangeOf.
- *Examples:* $x in [0, 255]$ and $x |-> y$ give $y in [0, 255]$. $x in {0, 1, 2}$ and
  $x |-> y + 5$ give $y in {p - 5, p - 4, p - 3}$. $x in [0, 255]$ and $x |-> y + 3$ give
  nothing, since $x = 0$ makes $y = p - 3$: the range would wrap.

= Query rules

A query is first read through the accepted equations.

#grid(columns: (1fr, 1fr), align: horizon,
  rule("Zero", family: "EQ", side: $e equiv 0$, $S tack.r e = 0$),
  rule("Match", family: "EQ", premises: ($e' = 0$,), side: [$e equiv c dot e'$, #h(0.4em) $c != 0$],
    $S tack.r e = 0$),
)

#rule("SumSplit", family: "EQ",
  premises: ($S tack.r G t_1 = 0 quad dots quad S tack.r G t_n = 0$,),
  side: $e equiv G dot (t_1 + dots.c + t_n)$,
  $S tack.r e = 0$)

#rule("BoundQuery", family: "NW",
  premises: ([$dom(x)$ for $x in vars(e)$],),
  side: [$e$ affine, #h(0.4em) $ival(e) subset.eq [0, h]$, #h(0.4em) $h < p$],
  $S tack.r e <= h$)

- *Zero and Match* (were trivial and N). Example: the constraint $2x - 2y = 0$ proves
  $x - y = 0$, with $c = 2$.
- *SumSplit* (was L). Example: $g a = 0$ and $g b = 0$ prove $g (a + b) = 0$.
- *BoundQuery* (was Itv). $e$'s integer reading lies in $ival(e) subset.eq [0, h]$, so it is
  $⟦e⟧$ (#fam("NW")). Example: $x + 2y$ with $x, y in [0, 3]$ has ival $[0, 9]$, so
  $S tack.r x + 2y <= 15$.

= Strategy (for the rules so far)

- *Inputs* come in calls from the caller. Each new constraint goes on a work list.
- *Store rules* read the work list until it is empty, so $S$ is saturated. Roots reads a
  constraint once it mentions one variable, after rewriting. Pin follows any narrowing to one
  value. A constraint goes back on the list when it is rewritten.
- *Roots' switches:* one root is used only with the "constants" switch on, or with the
  "one-hot" switch for an $x$ in $[0, 1]$. Several roots are used only with the one-hot
  switch. Roots finds the factorization from $e$'s top-level factors as written, or from the
  whole of $e$ when $e$ reads $x - c$ or $x^2 - x$.
- *Pending equations* come in one call (`add_solved_all`). They are checked one at a time,
  lowest index first, whenever the work list is empty. The caller's equations come first, in
  the caller's order. The check is Accept's premise $S tack.r x - t = 0$, tried with Zero,
  Match, NoWrapSplit and NonzeroCancel (§9). A caller's equation that fails waits, and is
  checked again when something it reads changes. Right after Accept, Shift, Mirror or
  NameRange moves $x$'s domain, and the work list reads the constraints that mentioned $x$.
- *Queries:* $S tack.r e = 0$ tries Zero $parallel$ Match $parallel$ NoWrapSplit $parallel$
  NonzeroCancel $parallel$ SumSplit $parallel$ CaseQuery. Here $parallel$ means: in this
  order, and the first that proves the goal wins. SumSplit proves its subgoals with Zero,
  Match, NoWrapSplit and NonzeroCancel only, and takes the sum as the query is written.
  $S tack.r e <= h$ is BoundQuery.
- *$bot$:* nothing is used, and the store stays as it was.

= Correctness

- *Soundness, for any strategy.* Every store rule keeps the invariant (§1), and every query
  rule proves only goals that hold in every model of $S$. Each rule is an instance of its
  family's lemma (§2).
- *Termination.* Domains only shrink, each variable is replaced at most once, and fresh names
  come only from inputs and from NameRange, at most one per replaced variable.
- *No completeness.* A goal the rules don't prove is Unknown. It may still hold.

= A run

Each step shows only the change, and the side-condition data on the right.

#run(
  $3x - 6 = 0, quad y + z - 100x - 100 = 0, quad 0 <= y <= 255 quad parallel quad
    y = 100x + 100 - z$,
  ("Roots", $add x in {2}$, $3x - 6 equiv 3 (x - 2)$),
  ("Pin", $add x |-> 2$, [now $y + z - 300 = 0$, and $P$ reads $y = 300 - z$]),
  ("Accept", $add y |-> 300 - z$, [$S tack.r y + z - 300 = 0$ by Match, $c = 1$]),
  ("Mirror", $add 45 <= z <= 300$, [$300 - [0, 255] = [45, 300]$, within $[0, p)$]),
)

= Names, code, and the rules still to convert

#table(
  columns: (auto, auto, 1fr),
  table.header([*Rule*], [*Was*], [*Code* (`src/polysolver/solver.py`)]),
  [Constraint, Range, RangeOf], [I1, I2, I3], [`add_premise`, `add_range`, `add_range_of`],
  [Empty, and dom (Meet, Hull)], [Empty, Meet, Hull], [`_narrow_domain`],
  [Pin], [Collapse], [`_substitute_pins`, `_substitute`],
  [Roots], [D], [`_rule_d`, `_factor_roots`],
  [Accept], [I4], [`add_solved_all`, `_check_equation`, `_check_solved`, `_substitute`;
    order: `_run_queue`],
  [Shift, Mirror, NameRange], [RT], [`_rule_rt`, `_rt_single`, `_rt_move`],
  [Zero, Match], [trivial, N], [`_rule_n`],
  [SumSplit], [L], [`_rule_l`],
  [BoundQuery], [Itv], [`bounded`, `interval`],
)

*Still to convert* (proposed names; the old name in parentheses):
- *One-hot groups:* OneHotSum and OneHotSelect (O).
- *No wrap:* NoWrapPin (S′), NoWrapSplit (S), IntBound and IntBoundOpen (IB and its open end).
- *Nonzero factors:* NonzeroIndex, Roots over several variables, and Propose (NZ′);
  NonzeroCancel (NZ); ExcludeRoot (X).
- *Cases:* CaseFix (C), CaseQuery (QC).
- *Definitions and forks:* UnitCancel (U), SplitQuot (Q), SplitCase (I), Vacuous, AnyOf, and
  the forks themselves.
- *Proposed, not built:* gated ranges with OpenGate (I5, GR), CaseHull (H), LinComb (LC), QC's
  fork tier, and U and Q on the full query ladder.
