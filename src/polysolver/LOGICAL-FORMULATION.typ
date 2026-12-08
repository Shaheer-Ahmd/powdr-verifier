// PolySolver: the rules as a calculus. Typeset version of LOGICAL-FORMULATION.md;
// keep the two in sync.
// Build: typst compile src/polysolver/LOGICAL-FORMULATION.typ

#set document(title: "PolySolver: the rules as a calculus")
#set page(paper: "a4", margin: (x: 2.2cm, y: 2.4cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt)
#set par(justify: true)
#show heading: set block(above: 1.6em, below: 0.9em)
#show heading.where(level: 1): set text(size: 15pt)
#show raw: set text(font: "DejaVu Sans Mono", size: 8.5pt)
#set table(stroke: 0.5pt + luma(170), inset: (x: 6pt, y: 5pt))
#show table: set par(justify: false)
#set table.cell(breakable: false)

// ------------------------------------------------------------------ notation

#let lo = math.italic("lo")
#let hi = math.italic("hi")
#let vars = math.op("vars")
#let rng = math.op("range")
#let fset = math.op("set")
#let cons = math.op("cons")
#let acc = math.op("acc")
#let nz = math.op("nz")
#let groups = math.op("groups")
#let gates = math.op("gates")
#let dom = math.op("dom")
#let onehot = math.op("onehot")
#let anyof = math.op("AnyOf")
#let cs = math.op("cases")
// The "?" of a Case, with room around it.
#let qm = $#h(0.25em) ? #h(0.25em)$

#let muted = luma(95)
#let checkcolor = rgb("#3d5a80")

// A code name, small and muted.
#let cn(s) = text(size: 0.85em, fill: muted, raw(s))
// A rule's name with its code names under it, for the table in B3.
#let rc(name, ..codes) = [#name #linebreak() #codes.pos().map(cn).join(linebreak())]

// The fraction: the premises, then the side condition in brackets and in its own colour, a
// bar, and the conclusion. The premises are one row, or a list of rows when the first item is
// itself a list.
#let fraction(premises, side, conclusion) = context {
  let rows = ()
  let prows = if premises.len() > 0 and type(premises.at(0)) == array { premises } else { (premises,) }
  for r in prows { if r.len() > 0 { rows.push(r.join(h(2.4em))) } }
  if side != none { rows.push(text(fill: checkcolor)[\[#h(0.3em)#side#h(0.3em)\]]) }
  let w = calc.max(0pt, ..rows.map(r => measure(r).width), measure(conclusion).width) + 1.6em
  grid(
    columns: (w,),
    align: center,
    row-gutter: 0.5em,
    ..rows,
    line(length: w, stroke: 0.6pt),
    conclusion,
  )
}

// A box for one rule or transition: its name, its code names on the right (Part B only), the
// body, and a note.
#let card(name, code: none, note: none, body) = {
  let codes = if code == none { () } else if type(code) == array { code } else { (code,) }
  block(
    breakable: false,
    width: 100%,
    fill: luma(247),
    stroke: (left: 2.5pt + luma(165)),
    inset: (left: 12pt, right: 12pt, top: 9pt, bottom: 11pt),
    above: 1.2em,
    below: 1.2em,
  )[
    #grid(
      columns: (1fr, auto),
      align: (left + horizon, right + horizon),
      text(weight: "bold", name),
      if codes.len() > 0 { codes.map(cn).join(text(fill: muted)[, ]) } else [],
    )
    #v(0.35em)
    #body
    #if note != none {
      v(0.45em)
      set par(justify: false)
      text(size: 0.93em, note)
    }
  ]
}

// A rule of Part A.
#let rule(name, premises: (), side: none, note: none, conclusion) = card(
  name, note: note, align(center, fraction(premises, side, conclusion)))

// The arrow of a transition, with the Part A rules it applies under it (none: a bare arrow).
// The arrow stretches to the width of the rules.
#let arrow(rules) = if rules == none { $==>$ } else { context {
  let lab = text(size: 0.8em, fill: muted, rules)
  let w = calc.max((measure(lab).width + 0.8em).to-absolute(), (2.2em).to-absolute())
  let gap = 0.15em
  box(baseline: measure(lab).height + gap, stack(dir: ttb, spacing: gap,
    align(center, box(width: w, $stretch(=>, size: #w)$)),
    align(center, box(width: w, align(center, lab)))))
} }

// A transition of Part B: one or more lines "state ==> state", each a tuple
// (from, to, condition), (from, to, condition, rules) or (from, to, condition, rules, where),
// with its condition under it, and the set that rho is drawn from under that.
#let step(name, code: none, note: none, ..lines) = card(name, code: code, note: note, {
  set par(justify: false)
  align(center, stack(spacing: 1.1em, ..lines.pos().map(l => {
    let rows = (
      [#l.at(0) #h(0.7em) #arrow(l.at(3, default: none)) #h(0.7em) #l.at(1)],
      text(fill: checkcolor)[if #l.at(2)],
    )
    let wh = l.at(4, default: none)
    if wh != none { rows.push(text(fill: checkcolor)[where #wh]) }
    stack(spacing: 0.45em, ..rows)
  })))
})

// ------------------------------------------------------------------ title

#align(center)[
  #text(size: 17pt, weight: "bold")[PolySolver: the rules as a calculus]
]
#v(1em)

PolySolver searches for proofs over $FF_p$. Write $Gamma tack.r q$ when the rules derive $q$
from the assumptions $Gamma$. Soundness means that every model of $Gamma$ satisfies each such
$q$. The solver returns Implied when it finds a proof and Unknown when its search ends without
one. Part A gives the rules, and why each is sound where that is not obvious. Part B gives the
solver: what it records, how its state changes, and where it uses each rule.

An Implied answer comes with a _certificate_: its derivation, a tree of Part A rules whose
leaves are the caller's facts and the query's definitions. A checker, such as one written in
Lean, verifies each step against its rule; since every rule is sound, every model of $Gamma$
then satisfies $q$, without trusting the solver. Part A is thus the vocabulary of certificates,
and each arrow in Part B names the rules that a record's derivation gains.

= Part A. The logic

== A1. Facts and models

*Models.* $p$ is an odd prime. A model $M$ gives each variable a value in $FF_p$. For a polynomial $e$, $⟦e⟧$ is the
integer in $[0, p)$ that stands for $e$'s value in $M$. The examples take
$p = 2^31 - 2^27 + 1 = 2013265921$.

The _signed value_ of a constant $c$ is the integer in $(-p\/2, p\/2)$ congruent to $c$. An
affine $e$ is written $w_0 + w_1 x_1 + dots.c + w_n x_n$, with distinct $x_i$ and each $w_i$ the
signed value of its coefficient. Its _integer value_ in $M$ is the ordinary integer
$N(e) = w_0 + sum w_i ⟦x_i⟧$, not reduced mod $p$. For a variable, $N(x) = ⟦x⟧$; for an
expression, $N(e)$ can be negative or above $p$.

*Facts.* A fact holds in a model as the table says. A model of a set of facts is a model in
which all of them hold.

#align(center, table(
  columns: 2,
  align: (left, left),
  table.header([*Fact*], [*Holds in $M$ when*]),
  $e = 0$, [$e$'s value is 0],
  $e != 0$, [$e$'s value is not 0],
  $lo <= e <= hi$, [$lo <= ⟦e⟧ <= hi$, for integers $lo$ and $hi$: a _range_. As $⟦e⟧$ lies in
    $[0, p)$, it never holds if #box($lo > hi$), $hi < 0$ or $lo >= p$],
  $e in D$, [$⟦e⟧ in D$, for a finite set of integers $D$: a _finite set_],
  $L <= N(e) <= H$, [$L <= N(e) <= H$, for an affine $e$ and integers $L$ and $H$: an _integer
    range_],
  $onehot(x_1, dots, x_n)$, [one $x_i$ is 1, and the others are 0],
  $g != 0 => lo <= e <= hi$, [$lo <= e <= hi$, or $g = 0$: a _gated range_],
  $anyof(G_1, dots, G_k)$, [for some $i$, every fact in the list $G_i$ holds],
  $bot$, [never],
))

$e in [lo, hi]$ is another way to write $lo <= e <= hi$, and $N(e) = 0$ stands for
$0 <= N(e) <= 0$. Two facts hold in every model and need no premises: $0 <= e <= p - 1$ for any
$e$ (FullRange, A3), and $c != 0$ for a nonzero constant $c$ (NonzeroConst, A6).

*Definitions.* A query may define variables that the caller's facts do not mention. A
definition of $f$ is a fact about $f$:

#align(center, table(
  columns: 2,
  align: (left, left),
  table.header([*Definition*], [*Holds in $M$ when*]),
  $f := t$, [$f - t = 0$],
  $f := (c = 0 qm a : b)$, [$f = a$ if $c = 0$, and $f = b$ otherwise: a _Case_],
  $f := n\/d$, [the Case $f := (d = 0 qm 0 : n dot d^(-1))$ holds],
))

The branches $a$ and $b$ may be Cases themselves. $d^(-1)$ stands for the inverse of $d$; only
UnitCancel uses it, and only where $d != 0$.

*Derivations.* $Gamma$ is a set of facts: the caller's facts, the query's definitions, and,
inside Split or Cases, the case's assumption. $Gamma tack.r phi$ means the rules derive $phi$
from $Gamma$; every fact in $Gamma$ is derived from $Gamma$. $Gamma ⊨ phi$ means $phi$ holds in
every model of $Gamma$. Each rule is sound, so
$ Gamma tack.r phi quad ==> quad Gamma ⊨ phi $
Derivations are monotone: if $Gamma subset.eq Gamma'$, everything derived from $Gamma$ is
derived from $Gamma'$.

#block(sticky: true)[*Rules.* A rule is written]

#rule("Name", premises: ([premises],), side: [side condition], [conclusion])

+ The premises and the conclusion are facts derived from $Gamma$. Split, Cases and Define also
  have premises $Gamma, psi tack.r phi$: $phi$ derived with the assumption $psi$ added.
+ A premise may also be a _condition_: a statement about constants only, such as $c != 0$ for
  a constant $c$, or $H < p$. It holds in every model or in none, so it is checked rather than
  derived. Conditions come after the facts.
+ The side condition, in brackets, is about the form of polynomials: $equiv$, which variables
  occur, being affine. It never mentions a model. Conditions and side conditions contain
  exactly what soundness needs; when the solver applies a rule is a matter for Part B.
+ Letters such as $e$, $x$, $D$ and $phi$ stand for any polynomial, variable, finite set or
  fact, and $lo$, $hi$, $L$, $H$ and $j$ for integers. A letter that appears in a set or a
  bound, such as $a$ and $b$ in Invert, stands for a constant. Within a rule, a letter means
  the same thing each time.
+ Premises are matched up to $equiv$: a fact $phi'$ meets a premise $phi$ when
  $phi' equiv phi$; for example, $e' = 0$ meets $e = 0$ when $e' equiv e$.
+ Every fact follows from $bot$ (ExFalso, A5).

*Notation.*
- $e equiv e'$: $e$ and $e'$ are equal as polynomials over $FF_p$, after expanding. For facts,
  $phi equiv phi'$: the same kind of fact, with the same sets and constants, and polynomials
  that are $equiv$ place by place.
- $vars(e)$: the variables of $e$.
- In a set written with braces, a field value stands for its representative: ${-b\/a}$ is
  ${⟦-b\/a⟧}$.
- $a dot (D - b)$: the set ${⟦a dot (v - b)⟧ : v in D}$.
- $phi[x := t]$: $phi$ with $x$ replaced by $t$ in all its polynomials. It is only compared, so
  it may have a polynomial where a fact has a variable.

== A2. Equality

Equal values may replace each other, and a polynomial that is 0 stays 0 when scaled. Scaling one
that is not 0 needs a factor that is not 0: NonzeroMul (A6).

#rule("Zero",
  side: $e equiv 0$,
  $e = 0$)

#rule("Match",
  premises: ($e' = 0$,),
  side: $e equiv c dot e'$,
  note: [_Example:_ $2x - 2y = 0$ gives $x - y = 0$, with $c = 2^(-1)$.],
  $e = 0$)

#rule("SumSplit",
  premises: ($G t_1 = 0 quad dots quad G t_n = 0$,),
  side: $e equiv G dot (t_1 + dots.c + t_n)$,
  note: [_Example:_ $g a = 0$ and $g b = 0$ give $g (a + b) = 0$.],
  $e = 0$)

#rule("Rewrite",
  premises: ($x - t = 0$, $phi$),
  side: [$phi[x := t] equiv phi'[x := t]$; #h(0.4em) no integer range in $phi$],
  note: [Sound: in a model of $x - t = 0$, $x$ has the value of $t$, so each polynomial of $phi$
    has the same value as its image in $phi[x := t]$, and the same holds for $phi'$. Since
    $phi[x := t] equiv phi'[x := t]$, $phi$ and $phi'$ are facts of the same kind whose
    polynomials have equal values place by place, and whether such a fact holds depends only on
    those values. That fails for an integer range, even one inside an AnyOf, since $N(e)$ depends
    on how $e$ is written:
    with #box($x - (y - 3) = 0$) and $⟦y⟧ = 1$, $N(x) = p - 2$ but $N(y - 3) = -2$. The rule works
    both ways: $phi'$ may be $phi[x := t]$, or $phi$ may be $phi'[x := t]$. With several
    equations, it applies once for each. _Examples:_
    - $x - 2 = 0$ turns $y + z - 100x - 100 = 0$ into $y + z - 300 = 0$.
    - $x - t = 0$ turns $x in D$ into $t in D$, and $t in D$ into $x in D$.
    - $m - 1 = 0$ turns the fact $1 != 0$ into $m != 0$.
    - $x - t = 0$ and $r - t = 0$ turn $x in D$ into $r in D$, in two steps through
      $t in D$.],
  $phi'$)

== A3. Ranges and finite sets

A range $lo <= e <= hi$ and a finite set $e in D$ say where $⟦e⟧$ lies. These rules derive and
combine them; Hull and Enumerate turn one kind into the other.

#rule("FullRange",
  note: [It stands for the range of a variable that has no range of its own.],
  $0 <= e <= p - 1$)

#rule("Weaken",
  premises: ($lo <= e <= hi$, $lo' <= lo$, $hi <= hi'$),
  note: [_Example:_ $x + 2y in [0, 9]$ gives $x + 2y in [0, 15]$.],
  $lo' <= e <= hi'$)

#rule("Hull",
  premises: ($e in D$, $D != emptyset$),
  note: [_Example:_ $x in {0, 1, 2}$ gives $0 <= x <= 2$.],
  $min D <= e <= max D$)

#rule("Enumerate",
  premises: ($lo <= e <= hi$,),
  note: [_Example:_ $2 <= x <= 2$ gives $x in {2}$.],
  $e in {lo, lo + 1, dots, hi}$)

#rule("Meet",
  premises: ($lo <= e <= hi$, $lo' <= e <= hi'$),
  note: [_Example:_ $x in [0, 255]$ and $x in [3, 300]$ give $x in [3, 255]$.],
  $max(lo, lo') <= e <= min(hi, hi')$)

#rule("MeetSet",
  premises: ($e in D$, $e in D'$),
  $e in D inter D'$)

#rule("Filter",
  premises: ($e in D$, $lo <= e <= hi$),
  note: [_Example:_ $x in {1, 2, 300}$ and $x in [0, 255]$ give $x in {1, 2}$.],
  $e in {v in D : lo <= v <= hi}$)

#rule("Pin",
  premises: ($e in {v}$,),
  $e - v = 0$)

#rule("Invert",
  premises: ($a y + b in D$, $a != 0$),
  note: [Sound: $y = a^(-1) ((a y + b) - b)$. A range moves onto $y$ by IntBound (A7) instead.
    _Example:_ $y + 5 in {0, 1, 2}$ gives $y in {p - 5, p - 4, p - 3}$.],
  $y in a^(-1) dot (D - b)$)

#rule("ExcludeRoot",
  premises: ($e - v != 0$, $e in D$),
  note: [_Example:_ $x != 0$ and $x in {0, 1, 2}$ give $x in {1, 2}$. NonzeroMul, with the
    constant $a^(-1)$, turns $a x + b != 0$ into $x - v != 0$, with $v = -b\/a$.],
  $e in D without {v}$)

#rule("ExcludeLow",
  premises: ($e - lo != 0$, $lo <= e <= hi$),
  note: [A root inside a range would leave two pieces, which no range can hold, so only a root
    at an end is removed. _Example:_ $x != 0$ and $x in [0, 255]$ give $x in [1, 255]$.],
  $lo + 1 <= e <= hi$)

#rule("ExcludeHigh",
  premises: ($e - hi != 0$, $lo <= e <= hi$),
  $lo <= e <= hi - 1$)

#rule("OpenGate",
  premises: ($g != 0 => lo <= e <= hi$, $g != 0$),
  note: [_Example:_ $m != 0 => v - 1 in [0, 255]$ and $m - 1 = 0$. Rewrite with $m - 1 = 0$
    turns $1 != 0$ (NonzeroConst) into $m != 0$, and OpenGate gives $v - 1 in [0, 255]$.],
  $lo <= e <= hi$)

== A4. Definitions

A Case takes the value of the branch that its condition picks, and a new name may stand for any
expression.

#rule("CaseZero",
  premises: ($f := (c = 0 qm a : b)$, $c = 0$),
  note: [When $a$ is a polynomial, $f := a$ is the fact $f - a = 0$ (A1); when $a$ is a Case, it
    is a definition again.],
  $f := a$)

#rule("CaseNonzero",
  premises: ($f := (c = 0 qm a : b)$, $c != 0$),
  $f := b$)

#rule("Define",
  premises: ($Gamma, r - e = 0 tack.r phi$,),
  side: [$r in.not vars(e)$, and $r$ occurs in no fact of $Gamma$ and not in $phi$],
  note: [Sound: every model of $Gamma$ extends to $r$, by giving $r$ the value of $e$. The
    extension satisfies $Gamma$ and #box($r - e = 0$), so $phi$ holds in it, and $phi$ does not
    mention $r$. _Example:_ the solver names $x + 2y$ as $r$, with #box($r - x - 2y = 0$), and proves a goal
    about $x$ and $y$ from $r$'s range; the goal holds without $r$.],
  $Gamma tack.r phi$)

== A5. Disjunction and contradiction

AnyOf proves a disjunction from one of its options. EmptySet, EmptyRange and Conflict find that
no model exists, and ExFalso then gives any fact.

#rule("AnyOf",
  premises: ([for some $i$: #h(0.4em) every $g in G_i$],),
  $anyof(G_1, dots, G_k)$)

#rule("ExFalso",
  premises: ($bot$,),
  $phi$)

#rule("EmptySet",
  premises: ($e in emptyset$,),
  note: [MeetSet, Filter and ExcludeRoot give $e in emptyset$ from facts that no value
    satisfies.],
  $bot$)

#rule("EmptyRange",
  premises: ($lo <= e <= hi$, $hi < lo$),
  note: [Meet gives such a range from two ranges that do not overlap.],
  $bot$)

#rule("Conflict",
  premises: ($e != 0$, $e = 0$),
  $bot$)

== A6. No zero divisors

In $FF_p$, $a b = 0$ only if $a = 0$ or $b = 0$.

#rule("NonzeroConst",
  side: [$e equiv c$, #h(0.4em) $c$ a nonzero constant],
  $e != 0$)

#rule("NonzeroMul",
  premises: ($a != 0$, $b != 0$),
  side: $e equiv a dot b$,
  note: [With a constant $a$, it scales a fact $b != 0$, and $a != 0$ is needed there too:
    $0 dot b$ is 0 whatever $b$ is. _Examples:_
    - $2x - 2 != 0$ gives $x - 1 != 0$, with $a = 2^(-1)$ and $2^(-1) != 0$ by NonzeroConst.
    - $x != 0$ and $y - 1 != 0$ give $x y - x != 0$.],
  $e != 0$)

#rule("Cancel",
  premises: ($F dot G = 0$, $G != 0$),
  note: [_Example:_ $(a - f)(f + 256 - a) = 0$ and $f + 256 - a != 0$ give $a - f = 0$. With
    several nonzero factors $G_1, dots, G_m$, Cancel applies once for each:
    $F dot G_1 dots.c G_m = 0$ is $(F dot G_1 dots.c G_(m-1)) dot G_m = 0$.],
  $F = 0$)

#rule("Roots",
  premises: ($F = 0$, $c != 0$, $a_1, dots, a_n != 0$),
  side: $F equiv c dot (a_1 x + b_1) dots.c (a_n x + b_n)$,
  note: [Sound: $c != 0$, so one factor is 0. _Example:_ $x (x - 1)(x - 2) = 0$ gives
    $x in {0, 1, 2}$.],
  $x in {-b_1\/a_1, dots, -b_n\/a_n}$)

#rule("UnitCancel",
  premises: ($d_1 != 0 #h(0.4em) dots #h(0.4em) d_k != 0$, $q' = 0$),
  side: [$q' equiv (d_1 dots.c d_k) dot q$ modulo the polynomials $d_i dot d_i^(-1) - 1$],
  note: [Sound: where each $d_i != 0$, $d_i dot d_i^(-1) - 1 = 0$, so $q'$ and
    $(d_1 dots.c d_k) dot q$ have the same value, and $q = 0$ if and only if
    #box($(d_1 dots.c d_k) dot q = 0$). The $d_i$ are usually the $d$ whose inverses occur in
    $q$, but the list may hold others: one whose inverse $q$ does not contain only multiplies
    $q$ by a factor that is not 0. _Example:_
    with $s != 0$ and $f := 1\/s$, the goal $s (1 - s f) = 0$ becomes
    $s - s^2 dot s^(-1) = 0$. Times $s$ it is $s^2 - s^2 equiv 0$.],
  $q = 0$)

== A7. Integer values

These rules work with integer values (A1). Interval and IntervalGroup give an integer range from
the ranges of $e$'s variables. The other rules connect $N(e)$ with $e$ through two facts:
- $N(e)$ is congruent to $e$ mod $p$, since each signed value is congruent to its coefficient.
  So $⟦e⟧ = N(e) mod p$, and $e = 0$ if and only if $N(e)$ is a multiple of $p$.
- The only multiple of $p$ in $(-p, p)$ is 0.

In the side conditions below, the integers $w_0$, $w$ and $w_i$ are signed values:
#box($e equiv w x + r$) means that $w$ is the signed value of $x$'s coefficient in $e$, so that
#box($N(e) = w ⟦x⟧ + N(r)$).

A constraint stored scaled, such as $2^(-1) x - y = 0$, can have an integer range too wide for
ExactZero until it is multiplied through; B3 (Scaling) says how the solver does that.

#rule("Interval",
  premises: ($l_1 <= x_1 <= h_1 quad dots quad l_n <= x_n <= h_n$,),
  side: $e equiv w_0 + w_1 x_1 + dots.c + w_n x_n$,
  note: [Sound: each $w_i ⟦x_i⟧$ lies between $w_i l_i$ and $w_i h_i$. A variable with no range
    of its own has $0 <= x <= p - 1$ (FullRange). _Examples:_
    - $x + 2y$ with $x, y in [0, 3]$: $0 <= N(x + 2y) <= 9$.
    - $x - 3$ with $x in [0, 255]$: $-3 <= N(x - 3) <= 252$.],
  $w_0 + sum min(w_i l_i, w_i h_i) <= N(e) <= w_0 + sum max(w_i l_i, w_i h_i)$)

#rule("IntervalGroup",
  premises: ($L <= N(r) <= H$, $onehot(x_1, dots, x_m)$),
  side: [$e equiv r + w_1 x_1 + dots.c + w_m x_m$, #h(0.4em) no $x_i$ in $r$],
  note: [$w_i$ is 0 for a member not in $e$. Sound: exactly one member $x_k$ is 1, so
    $N(e) = N(r) + w_k$. _Example:_ with $onehot(l_0, l_1, l_2, l_3)$ and $b in [0, 7]$,
    $r = b - 31$ has $-31 <= N(r) <= -24$, so #box($e = 8 l_1 + 16 l_2 + 24 l_3 + b - 31$) has
    $-31 <= N(e) <= 0$.],
  $L + min w_i <= N(e) <= H + max w_i$)

#rule("ExactZero",
  premises: ($e = 0$, $L <= N(e) <= H$, $-p < L$, $H < p$),
  note: [Sound: $e = 0$ makes $N(e)$ a multiple of $p$, and the only one in $(-p, p)$ is 0. So
    $e = 0$ becomes an equation between ordinary integers. _Example:_ $x + 2y - 5 = 0$ with
    $x in [0, 3]$ and $y in [0, 255]$ has #box($-5 <= N(x + 2y - 5) <= 508$), so
    $N(x + 2y - 5) = 0$: $x + 2y = 5$ as integers.

    _Limit._ ExactZero is the only rule that turns $e = 0$ into an equation between integers,
    and it needs the window $[L, H]$ inside $(-p, p)$. If the window lies around another
    multiple of $p$, or contains more than one, ExactZero does not apply, and neither do IntBound
    and IntBoundGroup, which need $N(e) = 0$. _Example:_ $x + y + 2 = 0$ with
    $x, y in [p - 5, p - 1]$ has $2p - 8 <= N(x + y + 2) <= 2p$. Only $N = 2p$ fits, which
    makes $x = y = p - 1$, but the rules of A7 do not derive it.],
  $N(e) = 0$)

#rule("Reduce",
  premises: ($L <= N(e) <= H$, $0 <= L$, $H < p$),
  note: [Sound: $N(e)$ lies in $[0, p)$ and is congruent to $e$, so $⟦e⟧ = N(e)$. _Example:_
    $0 <= N(x + 2y) <= 9$ gives #box($x + 2y in [0, 9]$).

    _Limit._ Reduce needs the window $[L, H]$ inside $[0, p)$. Two kinds of window give no
    range of $e$:
    - one that crosses a multiple of $p$, since $e$'s values then wrap around $p$:
      #box($-3 <= N(x - 3) <= 252$), for #box($x in [0, 255]$), has $x = 0$ making $x - 3 = p - 3$, and
      $x = 3$ making it 0;
    - one that lies wholly in another stretch #box($[j p, (j + 1) p)$), whose range would be
      sound: #box($-300 <= N(r - 300) <= -45$) means #box($r - 300 in [p - 300, p - 45]$), but
      Reduce does not derive it.],
  $L <= e <= H$)

#rule("NonzeroInterval",
  premises: ($L <= N(G) <= H$, $j p < L$, $H < (j + 1) p$),
  note: [Sound: no multiple of $p$ lies in $[L, H]$, so $N(G)$ is not one, and $G != 0$.
    _Example:_ $f + 256 - a$ with $a, f in [0, 255]$ has $1 <= N(f + 256 - a) <= 511$ and
    $j = 0$, so #box($f + 256 - a != 0$).],
  $G != 0$)

#rule("IntBound",
  premises: ($N(e) = 0$, $L <= N(r) <= H$, $w > 0$),
  side: [$e equiv w x + r$, #h(0.4em) $x in.not vars(r)$],
  note: [Sound: as $x in.not vars(r)$, $N(e) = w ⟦x⟧ + N(r)$, so $w ⟦x⟧ = -N(r)$ lies in
    $[-H, -L]$; and $⟦x⟧$ lies in $[0, p)$. The conclusion bounds $⟦x⟧$ itself, so it never
    wraps around $p$. $L$ and $H$ may be any integers, as the rule is exact integer arithmetic.
    If no $x$ fits, for instance when $L > 0$, the conclusion has $hi < lo$, and EmptyRange gives
    $bot$. For a negative coefficient, apply the rule to $-e = 0$ (Match, $c = -1$).
    _Examples:_
    - $x + 2y - 5 = 0$ with $x in [0, 3]$ and $y in [0, 255]$: ExactZero gives
      $N(x + 2y - 5) = 0$. For $y$, $r = x - 5$ has $-5 <= N(r) <= -2$, so
      #box($y in [ceil(2\/2), floor(5\/2)] = [1, 2]$). Then for $x$, $r = 2y - 5$ has
      $-3 <= N(r) <= -1$, so $x in [1, 3]$.
    - A negative coefficient: $x - 2y + 3 = 0$ with $x in [0, 5]$ and $y in [0, 255]$. Match
      gives $-x + 2y - 3 = 0$, whose integer range $[-8, 507]$ gives $N = 0$ by ExactZero. For
      $y$, $r = -x - 3$ has $-8 <= N(r) <= -3$, so
      #box($y in [ceil(3\/2), floor(8\/2)] = [2, 4]$).
    - Moving a range: $x in [0, 255]$ and $x + y - 300 = 0$, with $y$ unranged. The integer
      range $[-300, p - 46]$ gives $N = 0$, and for $y$, $r = x - 300$ has
      $-300 <= N(r) <= -45$, so $y in [45, 300]$.

    _Limit._ IntBound takes any integers $L$ and $H$; its limit is its premise $N(e) = 0$,
    which only ExactZero gives, from a window of $N(e)$ inside $(-p, p)$. When Interval gives
    both windows from the same ranges, with $x in [l_x, h_x]$, $e$'s window is
    #box($[L + w l_x, H + w h_x]$). So IntBound needs #box($-p < L + w l_x$) and
    #box($H + w h_x < p$): $r$'s window must leave room for $w ⟦x⟧$ inside $(-p, p)$. It fails
    to in two ways:
    - $r$ reaches too low: #box($L + w l_x <= -p$). As $w l_x >= 0$, $r$'s window alone reaches
      $-p$, as when $e$ has a coefficient whose signed value is near $-p \/ 2$. In
      #box($x + 2^(-1) z = 0$) with $z in [0, 3]$, $2^(-1)$ has signed value
      #box($-(p - 1) \/ 2$), so $N(r)$ reaches #box($-3 (p - 1) \/ 2$). Scaling (B3) multiplies
      $e$ by 2 first, to $2x + z$.
    - $r$ and $w ⟦x⟧$ reach too high together: #box($H + w h_x >= p$). The wider $x$'s range
      and the larger $w$, the less room $r$ has at the top.
      - For an $x$ with no range of its own, #box($[l_x, h_x] = [0, p - 1]$), and in effect
        only $w = 1$ with $-p < L$ and $H <= 0$ fits. The third example fits, as
        #box($r = x - 300$) stays below 0. #box($x + y + 5 = 0$) with #box($x in [0, 255]$)
        does not: for $y$, $r = x + 5$ has #box($5 <= N(r) <= 260$), so
        #box($y in [p - 260, p - 5]$) is not derived.
      - For an $x$ whose range lies near $p$: in ExactZero's example #box($x + y + 2 = 0$)
        with #box($x, y in [p - 5, p - 1]$), $r = y + 2$ has #box($N(r) <= p + 1$), so
        #box($H + w h_x = 2p$).

    IntBoundGroup has the same limit, with IntervalGroup's window.],
  $max(0, ceil(-H \/ w)) <= x <= min(p - 1, floor(-L \/ w))$)

#rule("IntBoundGroup",
  premises: ($N(e) = 0$, $L <= N(r) <= H$, $onehot(x_1, dots, x_m)$, $-w_i in.not [L, H]$),
  side: [$e equiv r + w_1 x_1 + dots.c + w_m x_m$, #h(0.4em) no $x_j$ in $r$],
  note: [$w_j$ is 0 for a member not in $e$. Sound: the member $x_k$ that is 1 gives
    $N(e) = N(r) + w_k$, so $-w_k = N(r)$ lies in $[L, H]$, and $x_i$ is not that member.
    Members known to be 0 can be dropped from the group first (Pin, Rewrite and OneHotSum),
    which narrows IntervalGroup's range and helps ExactZero apply. _Example:_
    $onehot(l_0, l_1, l_2, l_3)$ and #box($8 l_1 + 16 l_2 + 24 l_3 + b - 31 = 0$) with
    $b in [0, 7]$. IntervalGroup gives $-31 <= N(e) <= 0$, so $N(e) = 0$ by ExactZero.
    #box($r = b - 31$) has $-31 <= N(r) <= -24$, so the member that is 1 has weight in
    $[24, 31]$: $l_0, l_1, l_2 in {0}$, and OneHotLast gives $l_3 in {1}$.],
  $x_i in {0}$)

#rule("NoWrap",
  premises: (
    ($G dot e = 0$, [$l_i <= a_i <= h_i$ (each $i$)], [$A_k <= N(L_k) <= B_k$ (each $k$)]),
    ([$c_i != 0$, $d_k != 0$ (each $i$, $k$)], $sum ⟦c_i⟧ h_i + sum ⟦d_k⟧ max(A_k^2, B_k^2) < p$),
  ),
  side: [$e equiv sum c_i a_i + sum d_k L_k^2$, #h(0.4em) each $L_k$ affine, #h(0.4em) $T$ an
    $a_i$ or an $L_k$],
  note: [Sound: the integer $I = sum ⟦c_i⟧ ⟦a_i⟧ + sum ⟦d_k⟧ N(L_k)^2$ is congruent to $e$, each
    of its terms is at least 0, and the condition puts $I$ below $p$. Where $G != 0$, $e = 0$,
    so $I$ is a multiple of $p$ in $[0, p)$, which is 0, and every term is 0. As each $⟦c_i⟧$ and
    $⟦d_k⟧$ is positive, $⟦a_i⟧ = 0$, and $N(L_k) = 0$, so $L_k = 0$. Where $G = 0$, #box($G dot T = 0$). $G$ may be 1. _Examples:_
    - $x + y^2 = 0$ with $x, y in [0, 100]$ gives $x = 0$ and $y = 0$, since
      $100 + 100^2 = "10,100" < p$.
    - $g (a + b) = 0$ with $a, b in [0, 10]$ gives $g a = 0$.],
  $G dot T = 0$)

#rule("OneHotSum",
  premises: ($x_1 + dots.c + x_n - 1 = 0$, [$0 <= x_i <= 1$ (each $i$)], $n < p$),
  note: [Sound: the integer sum lies in $[0, n] subset.eq [0, p)$ and is congruent to 1, so it
    is 1. A sum equal to 0 instead makes every $x_i$ 0, by NoWrap. _Example:_
    $a + b + c - 1 = 0$ with $a, b, c in [0, 1]$ gives $onehot(a, b, c)$.],
  $onehot(x_1, dots, x_n)$)

== A8. Case cover

Every model falls in one of the cases. For variables $V$, each $v$ with a finite set $D_v$, and
constraints $C$ over $V$, $cs(V, C)$ is the set of assignments $a$, with each $a(v) in D_v$,
that satisfy $C$. $Gamma, V = a$ is $Gamma$ with the facts $v - a(v) = 0$ for $v in V$.

#rule("Split",
  premises: ($Gamma, c = 0 tack.r phi$, $Gamma, c != 0 tack.r phi$),
  note: [Sound: every model has $c = 0$ or $c != 0$. _Example:_ $m := (y = 0 qm 0 : 1)$, and
    $phi$ is $m y - y = 0$. Where $y = 0$, CaseZero gives $m = 0$, and $phi$ becomes $-y = 0$,
    which holds; where $y != 0$, CaseNonzero gives $m = 1$, and $phi$ becomes $y - y = 0$.],
  $Gamma tack.r phi$)

#rule("Cases",
  premises: ($C$, [$v in D_v$ (each $v in V$)], [$Gamma, V = a tack.r phi$
    (each $a in cs(V, C)$)]),
  note: [Sound: every model of the premises agrees on $V$ with one case. _Examples:_
    - $x, y in {0, 1, 2}$ and $x y - 4 = 0$ have the one case $(2, 2)$, so $phi$ can be
      $x in {2}$.
    - $f_0, dots, f_3 in {0, 1, 2}$ with $f_0 + f_1 + f_2 + f_3\/2 - 1 = 0$ have four cases, one
      $f_i$ nonzero in each. $phi$ is $2 f_0 f_2 + f_1 f_2 + 2 f_1 f_3 + 3 f_2 f_3 = 0$, which
      holds in every one.
    - $s in {0, 1, 2}$, $r in [0, 10]$ and $u - r - s^2 = 0$. In the case $s = v$ the constraint
      becomes $u - r - v^2 = 0$. Interval and Reduce give $r + v^2 in [v^2, 10 + v^2]$, and
      Rewrite with the constraint gives $u in [v^2, 10 + v^2]$. So $phi$ can be
      $u in [0, 14]$, which holds in every case.],
  $Gamma tack.r phi$)

#rule("OneHotSelect",
  premises: ($onehot(x_1, dots, x_n)$, $c_0 + w_1 x_1 + dots.c + w_n x_n = 0$, $w_i != -c_0$),
  note: [$w_i$ is 0 for a member not in the constraint. Sound: the member $x_j$ that is 1 turns
    the constraint into $c_0 + w_j = 0$, so $x_i$ is not that member. _Example:_ with
    $onehot(a, b, c)$, $b + 2c - 2 = 0$ gives $a, b in {0}$, and OneHotLast gives
    $c in {1}$.],
  $x_i in {0}$)

#rule("OneHotLast",
  premises: ($onehot(x_1, dots, x_n)$, [$x_i in {0}$ (each $i != j$)]),
  $x_j in {1}$)

= Part B. The solver

== B1. The state

The solver's state is $S parallel P$. $P$ is the list of pending equations $x = t$: the
caller's, and the solver's own proposals. They become facts only when Accept checks them. $S$,
the store, is a record with seven parts, one for each kind of record:

#align(center, table(
  columns: 3,
  align: (left, left, left),
  table.header([*Part*], [*A record*], [*Stands for*]),
  [$cons$: constraints], $e$, $e = 0$,
  [$acc$: accepted equations], $x |-> t$, $x - t = 0$,
  [$rng$: ranges], $x |-> [lo, hi]$, $lo <= x <= hi$,
  [$fset$: finite sets], $x |-> D$, $x in D$,
  [$nz$: the non-zero index], $e$, $e != 0$,
  [$groups$: sum-to-one groups], $(x_1, dots, x_n)$, $onehot(x_1, dots, x_n)$,
  [$gates$: gated ranges], $(g, e, lo, hi)$, $g != 0 => lo <= e <= hi$,
))

$cons_S$, $acc_S$, $rng_S$, $fset_S$, $nz_S$, $groups_S$ and $gates_S$ are the parts of $S$.
$acc$, $rng$ and $fset$ map variables to records: $acc_S (x)$ and $fset_S (x)$ are $x$'s
records, for $x$ in $dom(acc_S)$ and $dom(fset_S)$, and $rng_S (x)$ is $x$'s range, or
#box($[0, p - 1]$) (FullRange) if $S$ has none. $x$ is _replaced_ when $x in dom(acc_S)$; queries then have
$acc_S (x)$ in place of $x$. If $x$ has a set, $rng_S (x)$ is its least range. $x$'s _domain_ is
its range and its finite set. $S tack.r phi$ means the rules derive $phi$ from the facts of $S$.

*Start.* The solver starts from $S_0 parallel P_0$. $S_0$ holds the caller's facts; a range
$lo <= e <= hi$ of an expression $e$ is held as $r - e = 0$ and $lo <= r <= hi$, for a new
internal name $r$, as Name (B2) does. $P_0$ holds the caller's equations. Facts that the caller
adds later count as if they had been in $S_0$, since derivations are monotone (A1).

*Invariant.* Every record carries a derivation of its fact by the rules of Part A. Its leaves
are the caller's facts, the definitions $r - e = 0$ of internal names, and, while a query runs,
the query's definitions and the assumption of the fork it runs in. A transition builds the
derivation of each record it writes from the derivations of the records it reads, by the rules
on its arrow (B2). So every transition keeps the invariant, and the order in which transitions
run affects only what is found, and at what cost.

*Answers.* A query asks a goal $q$: $e = 0$, $e in [0, h]$, or $anyof(G_1, dots, G_k)$ of such
goals; a list of goals that must all hold is AnyOf with one option. The answer is Implied only when the solver finds a derivation of $q$ from $S$, by the
checks of B3, and Unknown otherwise. Unknown does not mean that $q$ cannot be derived: from
$x in [0, 1]$, Cases derives $anyof(x = 0, x = 1)$, with a different option in each case, but
the solver tries the options one at a time, proves neither, and answers Unknown. A goal never
mentions an internal name, so Define (A4) removes the definitions of internal names from $q$'s
derivation, the newest first. An Implied $q$ therefore holds in every model of the caller's
facts, extended by values for the query's variables that satisfy its definitions.

== B2. Transitions

A transition is written
#align(center, [$S parallel P$ #h(0.4em) #arrow[$rho_1, dots, rho_k$] #h(0.4em) $S' parallel P'$])
with the condition for it on the lines below. The arrow lists the Part A rules that the
transition applies, in the order they apply; a rule may apply more than once, as Rewrite does
once for each record it rewrites. The derivation they build is the one the new record carries.
Most arrows name their rules. Narrow and Accept search for theirs: their arrows begin with
$rho_1, dots, rho_k$, the condition says what these rules derive, and a _where_ line says which
rules they come from. _$S$ gives $phi$_ means that the rules on the arrow, applied to records of
$S$, conclude $phi$. Arrows leave out FullRange and NonzeroConst, which have no premises, and the
Match or NonzeroMul step that Scaling (B3) can add.
A transition with no rules on its arrow stores no fact.

$S'$ is written as an update of $S$, part by part:
- $S[rng(x) := I]$ is $S$ with $x$'s range set to $I$, and likewise for $fset(x)$ and $acc(x)$.
- $S[nz := nz_S union {G}]$ is $S$ with the record $G$ added to $nz$, and likewise for $cons$
  and $groups$.
- $S[x := t]$ is $S$ with $t$ in place of $x$ in every polynomial of $cons$, $acc$, $nz$ and
  $gates$. Rewrite with #box($x - t = 0$) gives each changed record its derivation. Ranges, sets and
  groups belong to variables, and stay.
- Updates in one bracket apply together, and the parts that an update does not name stay as
  they are.

$P[x := t]$ is $P$ with $t$ in place of $x$ in each pending equation, and $P, (x = t)$ is $P$
with the equation $x = t$ added. A range $[lo, hi]$ of $x$ _met with $x$'s domain_ is
$[max(lo, lo'), min(hi, hi')]$, for $rng_S (x) = [lo', hi']$ (Meet). A finite set $D$ of $x$
met with $x$'s domain is $D inter fset_S (x)$ (MeetSet; $D$ itself if $x$ has no set), without
its values outside $rng_S (x)$ (Filter). A transition applies only if it changes the state.

#step("Name", code: "_declare_name",
  note: [The store keeps domains of variables only, so a range of a polynomial $e$ goes onto a
    new name $r$ for $e$. In the first line, OpenGate gives $lo <= e <= hi$. In the second, $x$
    is replaced by $e$ (Transfer), and Rewrite with $x - e = 0$ gives $e$ the range of $x$. The
    record $r - e$ is a new leaf, a definition, and Rewrite with it moves the range onto $r$.
    Every model extends by $r := e$, and Define (A4) removes the definition from an answer's
    derivation. If $x$ has a finite set, the second line also sets $fset(r) := fset_S (x)$. When
    $e$ is a variable, its range comes by Narrow (OpenGate in its lists); a constant $e$ stores
    nothing; and when $e$ already has a name $r$, Narrow moves the range onto $r$, by the same
    rules and Rewrite with #box($r - e = 0$).
    _Examples:_
    - The gate $m != 0 => v - 1 in [0, 255]$, once $m$ is replaced by 1, gives
      $r - v + 1 = 0$ and $r in [0, 255]$.
    - $x in [0, 255]$ and $x |-> a + 256 b$ give $r - a - 256 b = 0$ and $r in [0, 255]$.],
  ($S parallel P$, $S[cons := cons_S union {r - e}, rng(r) := [lo, hi]] parallel P$,
    [$(g, e, lo, hi) in gates_S$, $rho_1, dots, rho_k$ derive $g != 0$ from records of $S$, $e$
    is neither a variable nor a constant and has no name yet, and $r$ is a new internal name],
    [$rho_1, dots, rho_k$, OpenGate, Rewrite], [$rho_1, dots, rho_k$ are as for OpenGate in the
    lists of Narrow]),
  ($S parallel P$, $S[cons := cons_S union {r - e}, rng(r) := rng_S (x)] parallel P$,
    [$acc_S (x) = e$, $e$ is affine but neither a variable nor of the form $plus.minus y + b$, $e$ has no
    name yet, and $r$ is a new internal name], [Rewrite, Rewrite]))

#step("Narrow", code: "_narrow_domain",
  note: [A range of $x$ is kept as $x$'s set's least range, so a range derived for $x$ with a set
    narrows the set first (the second line). _Examples:_
    - With $rng_S (x) = [0, 255]$, $x in [0, 300]$ changes nothing.
    - With $fset_S (x) = {0, 1, 2}$, $x in [1, 5]$ gives the set ${1, 2}$ and the range $[1, 2]$.
    - With $rng_S (x) = [0, 255]$, $x in {1, 2, 300}$ gives the set ${1, 2}$ and the range
      $[1, 2]$.

    A conclusion $e = 0$ is never stored by itself: Cancel's $F$ feeds Roots, whose finite set
    comes here, and any other $e = 0$ is derived again when a goal asks for it. An empty result
    means the premises contradict each other (Contradictions).],
  ($S parallel P$, $S[rng(x) := I] parallel P$, [$rho_1, dots, rho_k$ derive $lo <= x <= hi$
    from records of $S$, #box($x in.not dom(fset_S)$), $I$ is $[lo, hi]$ met with $x$'s domain,
    and $I$ is not empty and smaller than $rng_S (x)$], [$rho_1, dots, rho_k$, Meet],
    [each $rho_i in$ {Match, NonzeroMul, Rewrite, Interval, IntervalGroup, ExactZero, Reduce,
    IntBound, OpenGate, ExcludeLow, ExcludeHigh, Cases, Zero, NoWrap, Cancel,
    NonzeroInterval, Meet, Weaken}]),
  ($S parallel P$, $S[fset(x) := D', rng(x) := I] parallel P$, [$rho_1, dots, rho_k$ derive
    $lo <= x <= hi$ from records of $S$, #box($x in dom(fset_S)$),
    #box($D' = {v in fset_S (x) : lo <= v <= hi}$), $D'$ is not empty and smaller than
    $fset_S (x)$, and #box($I = [min D', max D']$)], [$rho_1, dots, rho_k$, Filter, Hull],
    [$rho_1, dots, rho_k$ are as in the first line]),
  ($S parallel P$, $S[fset(x) := D', rng(x) := I] parallel P$, [$rho_1, dots, rho_k$ derive
    $x in D$ from records of $S$, $D'$ is $D$ met with $x$'s domain, $D'$ is not empty and
    smaller than $fset_S (x)$ (or #box($x in.not dom(fset_S)$)), and $I = [min D', max D']$],
    [$rho_1, dots, rho_k$, MeetSet, Filter, Hull], [each $rho_i in$ {NonzeroMul, Interval,
    IntervalGroup, ExactZero, NonzeroInterval, Cancel, NoWrap, Roots, IntBoundGroup,
    OneHotSelect, OneHotLast, ExcludeRoot, Cases, Enumerate, Rewrite}]))

#block[
#set par(justify: false)
*The lists $rho_1, dots, rho_k$.* The solver uses the lists below, with the code that applies
each. For a range of $x$:
- Interval, ExactZero, IntBound (#cn("_rule_ib"), #cn("_narrow_term")): from a linear
  constraint whose variables all have ranges, and whose integer range lies inside $(-p, p)$ for
  some $k$ in $K(e)$ (B3), as ExactZero needs. IntervalGroup joins Interval when the constraint
  holds members of a group. A constraint whose integer range lies elsewhere gives no range this
  way.
- Match, Interval, Reduce, Rewrite (#cn("_rule_ib_open"), #cn("_open_end_range")): from a
  linear constraint #box($c x + e' = 0$) that mentions an internal name and whose only unranged
  variable is $x$. Match gives #box($x - t = 0$), Interval and Reduce give a range of $t$, and
  Rewrite moves it onto $x$. IntervalGroup joins Interval when $t$ holds members of a group.
  Nothing follows when $t$'s integer range is not inside $[0, p)$, as Reduce needs (A7).
- OpenGate (#cn("_rule_gr")): from a gate $(g, x, lo, hi)$, once $g != 0$ is derived. When $g$
  is a nonzero constant, as it can become once its variables are replaced, $g != 0$ is
  NonzeroConst, and the list is OpenGate alone. Otherwise the cheap check (B3) derives
  #box($g - 1 = 0$). If #box($g - 1 equiv c (y - t)$) for a nonzero constant $c$ and a variable
  #box($y in.not vars(t)$), Match gives #box($y - t = 0$), and Rewrite with it turns $1 != 0$
  (NonzeroConst) into $g != 0$. The list is the cheap check's rules, then Match, Rewrite and
  OpenGate. A gate whose $g - 1$ has no such $y$ stays closed. _Example:_ from
  #box($m_1 + m_2 - 1 = 0$), Match gives #box($m_1 - (1 - m_2) = 0$) and Rewrite gives
  #box($m_1 + m_2 != 0$), so the gate #box($m_1 + m_2 != 0 => x in [0, 255]$) gives
  $x in [0, 255]$.
- NonzeroMul, ExcludeLow, or NonzeroMul, ExcludeHigh (#cn("_narrow_by_nonzero")): in a
  fork, from an index entry $a x + b != 0$ whose root $-b\/a$ is an end of $x$'s range.
- Cases (#cn("_rule_h_var")): for an unranged $x$, when a caller's equation is rejected; the
  equation is then checked again. In each case, Rewrite puts in the case's values, the open
  end's rules (Match, Interval, Reduce, Rewrite) give $x$ a range, Meet joins the ranges of
  several constraints, and Weaken widens the result to the range over all cases.
- OpenGate, Rewrite, or Rewrite, Rewrite (#cn("_rule_gr"), #cn("_rule_rt")): for a name $r$ of
  $e$, from a gate on $e$ or from #box($acc_S (x) = e$), as in Name; the last Rewrite, with
  #box($r - e = 0$), moves the range onto $r$.

For a finite set of $x$:
- Roots (#cn("_rule_d"), #cn("_rule_o")): from a constraint in $x$ alone, such as a group's sum
  #box($x - 1 = 0$) with one member.
- Cancel, Roots (#cn("_rule_nz_prime"), #cn("_rule_d_nonzero"), #cn("_narrow_to_roots")):
  from a constraint #box($F dot G_1 dots.c G_m = 0$) whose $G_i$ are known nonzero (B3). Before
  Cancel, NonzeroMul, or Interval and NonzeroInterval, give each $G_i != 0$ that is not a
  constant.
- Interval, NoWrap, Roots (#cn("_rule_s_pins"), #cn("_rule_o")): from a constraint whose
  variables all have ranges, by NoWrap with $G = 1$, such as a sum #box($x_1 + dots.c + x_n = 0$)
  of variables in $[0, 1]$.
- Interval, IntervalGroup, ExactZero, IntBoundGroup (#cn("_rule_ib")): from a constraint with
  two or more members of a group, under the same condition as IntBound.
- OneHotSelect (#cn("_rule_o_selector")): from a constraint over a group's members.
- OneHotLast (#cn("_rule_o_selector"), #cn("_rule_ib")): once OneHotSelect or IntBoundGroup
  leaves one member.
- NonzeroMul, ExcludeRoot (#cn("_narrow_by_nonzero")): in a fork, from an index entry
  $a x + b != 0$ whose root is in $x$'s set.
- Cases (#cn("_rule_c")): $x in {v}$, when a caller's equation is rejected; the equation is
  then checked again. In each case, Roots on the case's #box($x - v = 0$) gives $x in {v}$.
- Rewrite, Rewrite (#cn("_rule_rt")): for a name $r$ of #box($acc_S (x)$), $x$'s set moves onto
  $r$, as in Name.
]

#step("Fix", code: "_substitute_pins",
  note: [Pin gives $x - v = 0$, which $acc$ keeps as $x |-> v$, and Rewrite with it puts $v$ in
    place of $x$ in every other record and pending equation. _Example:_ step 2 of the run in
    B4.],
  ($S parallel P$, $S[x := v][acc(x) := v] parallel P[x := v]$, [$fset_S (x) = {v}$, and
    $x in.not dom(acc_S)$], [Pin, Rewrite]),
  ($S parallel P$, $S[x := v][acc(x) := v] parallel P[x := v]$, [$rng_S (x) = [v, v]$,
    $x in.not dom(fset_S)$, and $x in.not dom(acc_S)$], [Enumerate, Pin, Rewrite]))

#step("Index", code: "_rule_nz_prime",
  note: [_Example:_ in $(a - f)(f + 256 - a) = 0$ with $a, f in [0, 255]$, Interval gives
    $1 <= N(f + 256 - a) <= 511$, so NonzeroInterval gives $f + 256 - a != 0$, which enters the
    index.],
  ($S parallel P$, $S[nz := nz_S union {G}] parallel P$, [$S$ gives $G != 0$, $G$ is a factor
    of a polynomial in $cons_S$, and $G in.not nz_S$], [Interval, NonzeroInterval]))

#step("Group", code: "_rule_o",
  note: [OneHotSum reads a constraint $x_1 + dots.c + x_n - 1 = 0$ over variables in $[0, 1]$;
    Weaken first widens to $[0, 1]$ a member's range that is narrower. _Example:_ $a + b + c - 1 = 0$ with $a, b, c in [0, 1]$ adds the group $(a, b, c)$. When the
    sum is 0 instead, the same code gives each $x_i in {0}$ by Narrow, with NoWrap and Roots.],
  ($S parallel P$, $S[groups := groups_S union {(x_1, dots, x_n)}] parallel P$, [$S$ gives
    $onehot(x_1, dots, x_n)$, and $(x_1, dots, x_n) in.not groups_S$], [Weaken, OneHotSum]))

#step("Propose", code: "_nz_proposals",
  note: [_Example:_ $(a - f)(f + 256 - a) = 0$ with $a, f in [0, 255]$ proposes $f = a$.],
  ($S parallel P$, $S parallel P, (x = -t\/c)$, [$F dot G_1 dots.c G_m in cons_S$, each $G_i$
    is known nonzero (B3), $F equiv c x + t$, $c != 0$, and $x in.not vars(t)$]))

#step("ProposeSquare", code: "_square_equations",
  note: [A proposal is not a fact, so its arrow has no rules: Accept checks it.],
  ($S parallel P$, $S parallel P, (x = -t\/w)$, [$e in cons_S$,
    $e equiv sum c_i a_i + sum d_k L_k^2$, and some $L_k equiv w x + t$ has two or more
    variables]))

#step("Accept", code: "_check_solved",
  note: [$rho_1, dots, rho_k$ are found before $x |-> t$ is added: afterwards $x - t$ would
    become $t - t$, which is 0 whether or not the equation holds. Rewrite with $x - t = 0$ then
    puts $t$ in place of $x$ in every other record and pending equation. If $x$ was replaced
    earlier, by $acc_S (x) = t'$, the equation becomes $t' = t$: it is asked as the query
    $t' - t = 0$ and adds nothing. An equation that $S$ does not derive stays in $P$, and is
    checked again when a record it depends on changes.],
  ($S parallel P, (x = t)$, $S[x := t][acc(x) := t] parallel P[x := t]$, [$rho_1, dots, rho_k$
    derive $x - t = 0$ from records of $S$, $x in.not dom(acc_S)$, and $x in.not vars(t)$],
    [$rho_1, dots, rho_k$, Rewrite], [$rho_1, dots, rho_k$ are found by the checks of B3]))

#step("Transfer", code: "_rule_rt",
  note: [Once $x$ is replaced, no constraint mentions it and no rule would use its domain again,
    so the domain moves onto $t$ at once. Invert's code is #cn("_rt_move"). With $a = 1$, Scaling
    (B3) by $-1$ gives $y$ the positive coefficient that IntBound needs. The first line reads only
    $x$'s range, not $y$'s. For any other affine $t$, the second line of Name applies. That includes $a y + b$ with $a != plus.minus 1$: a
    range of $y$ alone would lose which values of $y$ fit, while #box($r - a y - b = 0$) with
    $r$'s domain keeps them. _Examples:_
    - $x in [0, 255]$ and $x |-> 300 - y$ give $y in [45, 300]$.
    - $x in {0, 1, 2}$ and $x |-> y + 5$ give $y in {p - 5, p - 4, p - 3}$.
    - $x in [0, 255]$ and $x |-> y + 3$ give nothing, even when $y$ has a range of its own: from
      $x$'s range alone, $y$ could also be $p - 3$, $p - 2$ or $p - 1$.
    - $x in [0, 255]$ and $x |-> a + 256 b$ give $r - a - 256 b = 0$ with $r in [0, 255]$, by
      Name.],
  ($S parallel P$, $S[rng(y) := I] parallel P$, [$acc_S (x) = t$, $t equiv a y + b$ with
    $a = plus.minus 1$, $S$ gives $lo <= y <= hi$ from $x - t = 0$, $rng_S (x)$ and
    #box($0 <= y <= p - 1$) (FullRange), $I$ is $[lo, hi]$ met with $y$'s domain, and $I$ is not
    empty and smaller than $rng_S (y)$], [Interval, ExactZero, IntBound, Meet]),
  ($S parallel P$, $S[fset(y) := D', rng(y) := I] parallel P$, [$acc_S (x) = t$,
    $t equiv a y + b$ with $a = plus.minus 1$, $D'$ is $a^(-1) dot (fset_S (x) - b)$ met with $y$'s domain, $D'$ is not
    empty and smaller than $fset_S (y)$ (or #box($y in.not dom(fset_S)$)), and
    $I = [min D', max D']$], [Rewrite, Invert, MeetSet, Filter, Hull]))

#card("Fork", code: "_assuming",
  note: [Copying only part of $S$, or fixing only some of $V$, is sound because derivations are
    monotone (A1). Forks nest to a fixed depth.])[
  Split and Cases have premises $Gamma, psi tack.r phi$, where $psi$ is $c = 0$, $c != 0$ or
  $V = a$. The solver proves one in a fork: a new state $S_psi parallel emptyset$. $S_psi$
  copies from $S$ the constraints near the goal, the accepted equations, domains and gated ranges
  they mention, and the non-zero index, and adds $psi$: $c$ to $cons$ for $c = 0$, $c$ to $nz$
  for $c != 0$, and $v - a(v)$ to $cons$ for each of the goal's own variables $v$ of $V$. $psi$
  is a leaf of the derivations made in the fork, and Split or Cases discharges it. The
  transitions run in the fork, which then answers $phi$; its records are then discarded.
]

*Contradictions.* EmptySet, EmptyRange and Conflict derive $bot$, and ExFalso gives every goal
from $bot$. The solver uses only Conflict, in two places: when a goal with a Case definition is
asked, and in a fork of Cases. If #box($S tack.r e = 0$) for an entry $e$ of the non-zero index,
the goal is Implied; in a fork for $c != 0$ that derives $c = 0$, this closes the branch, since
no model reaches it. The solver does not use any other contradiction (an empty domain, a one-hot
group none of whose members can be 1, constraints with no case, a product all of whose factors
are nonzero): it drops the update, and the domain stays as it was.

== B3. Answering a query

A rule answers a query when its conclusion is the goal; its premises are then asked in turn.
The *cheap check* of a goal $e = 0$ tries Zero, Match, NoWrap and Cancel; the *full check* then
tries SumSplit, splitting a factor of the goal as the query writes it, and Cases. A factor $G$
is *known nonzero* if it is a nonzero constant, is in $nz_S$, or NonzeroInterval gives
$G != 0$. The checks read a goal's polynomials with $acc_S$ put in; a premise found for a
polynomial so read is turned back into the polynomial as the goal writes it by Rewrite, and by
Match where it was scaled.

*Scaling.* The rules of A7 use the signed values of a constraint's coefficients, but a
constraint may be stored scaled, so that a coefficient is a large field element.
$2^(-1) x - y = 0$ says $x = 2y$, but #box($2^(-1) = (p + 1)\/2$) has signed value about $-p\/2$: with
$x, y in [0, 255]$, Interval gives the constraint an integer range reaching far below $-p$, and
ExactZero does not apply. So the solver also tries $k e$ for each $k$ in $K(e)$: $1$, $-1$, and
the inverse of each coefficient of $e$. Match gives $k e = 0$ from $e = 0$, and NonzeroMul,
with the constant $k^(-1)$, gives $G != 0$ from $k G != 0$. Here $2 e = x - 2y$ has $-510 <= N(2 e) <= 255$.

The table lists the rules that answer a query, with the code that applies each. The rules that
update the store are on the arrows of B2.

#table(
  columns: (1.15fr, 1.3fr, 1.3fr),
  table.header([*Rule*], [*Answers*], [*Its premises come from*]),
  rc("Zero, Match", "_rule_n"), $e = 0$, [$e' = 0$: a constraint],
  rc("NonzeroMul", "_nonzero_keys"), [$G != 0$, when another rule needs it as a premise],
    [an index entry, and a nonzero constant],
  rc("SumSplit", "_rule_l"), [$e = 0$, a product as the query writes it], [each $G t_i = 0$: the
    cheap check],
  rc("Rewrite", "_apply_solved"), [every goal: first for each definition $f := t$ of the query,
    whose $t$ may mention replaced variables, then for each #box($x in dom(acc_S)$)],
    [$f - t = 0$; #box($x - acc_S (x) = 0$)],
  rc("Cancel", "_rule_nz"), [$e = 0$, when a constraint is #box($F dot G_1 dots.c G_m = 0$) and
    $e equiv c dot F$], [each $G_i$ known nonzero],
  rc("NonzeroInterval", "_nonzero_by_interval"), [$G != 0$, inside Cancel], [Interval],
  rc("NoWrap", "_rule_s"), $G dot T = 0$, [a constraint, domains; Interval for each $L_k$],
  rc("Interval, Reduce, Rewrite, Weaken", "bounded"), [$e in [0, h]$: Interval, then Reduce,
    then Rewrite back to $e$ as the goal writes it, then Weaken; a variable with no range gives
    nothing], [domains],
  rc("UnitCancel", "_rule_u"), [a goal with an inverse], [$d != 0$: an index entry, or
    NonzeroConst when $d$ reads as a constant; $q' = 0$: the cheap check, then Cases],
  rc("CaseZero, CaseNonzero", "_rule_i"), [a goal with a Case definition], [$c = 0$: the cheap
    check; $c != 0$: a nonzero constant or an index entry],
  rc("Split", "_rule_i_split"), [a goal with a Case definition whose $c$ is neither known 0 nor
    known nonzero], [two forks],
  rc("Cases", "_rule_qc", "_qc_fork"), [$e = 0$, in the full check], [each case: $q$ with the
    case's values put in is 0, or the cheap check proves it, or it does so in a fork that fixes
    the goal's own variables of $V$],
  rc("AnyOf", "_any_of"), $anyof$, [the lists $G_i$ in order, each goal asked as a query],
  rc("Conflict, ExFalso", "_nonzero_contradicted"), [every goal, see Contradictions (B2)], [an index
    entry],
  [Define], [every Implied goal whose derivation uses an internal name], [the name's record
    $r - e$],
)

== B4. A run

#block(breakable: false)[
The caller gives $3x - 6 = 0$, $y + z - 100x - 100 = 0$ and $0 <= y <= 255$, and the equation
#box($y = 100x + 100 - z$). Each row is one transition, with the rules on its arrow.

#table(
  columns: (auto, auto, 0.9fr, 1.6fr),
  table.header([], [*Transition*], [*Rules on the arrow*], [*What happens*]),
  [1], [Narrow], [Roots, Filter, Hull], [$3x - 6 equiv 3 (x - 2)$ gives $x in {2}$; $x$'s set
    becomes ${2}$, and its range $[2, 2]$],
  [2], [Fix], [Pin, Rewrite], [$x - 2 = 0$ is stored as $x |-> 2$. The constraint becomes
    #box($y + z - 300 = 0$), and the pending equation $y = 300 - z$],
  [3], [Accept], [Match, Rewrite], [Match, with $c = 1$, gives $y - (300 - z) = 0$ from the
    constraint, and $y |-> 300 - z$ is stored],
  [4], [Transfer], [Interval, ExactZero, IntBound, Meet], [With $z$ unranged,
    #box($-300 <= N(y + z - 300) <= p - 46$), so #box($N(y + z - 300) = 0$), and
    #box($z in [45, 300]$). $z$'s range becomes $[45, 300]$],
)
]
