// Compile from this checkout:
// typst compile experiments/no_smt/polysolver-discharge.typ \
//   experiments/no_smt/polysolver-discharge.pdf
#set document(title: "Discharging optimizer obligations with PolySolver")
#set page(paper: "a4", margin: (x: 22mm, y: 21mm),
  header: [#text(size: 8pt, fill: rgb("#667085"))[PolySolver · contract, soundness, and application]],
  footer: context align(right, text(size: 9pt, counter(page).display("1"))))
#set text(font: "Libertinus Serif", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.58em, spacing: 0.7em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): set text(font: "Avenir Next", size: 15pt, fill: rgb("#17365a"))
#show heading.where(level: 2): set text(font: "Avenir Next", size: 11.5pt, fill: rgb("#17365a"))
#show math.equation: set text(font: "STIX Two Math")
#show raw: set text(font: "DejaVu Sans Mono", size: 0.84em)
#show raw.where(block: true): it => block(width: 100%, inset: 9pt,
  fill: rgb("#f4f6f8"), radius: 3pt, it)
#show table.cell: set par(justify: false)
#let code(s) = raw(s)
#let impl(path, symbol) = block(above: 3pt, below: 5pt)[
  #text(size: 8.8pt, fill: rgb("#667085"))[Implementation: #code(path) \ #code(symbol).]
]
#let callout(body) = block(width: 100%, inset: 10pt,
  fill: rgb("#edf3fa"), stroke: (left: 2pt + rgb("#315c89")), body)
#let run = json("RESULTS.json")

#v(8mm)
#text(font: "Avenir Next", size: 25pt, weight: "bold", fill: rgb("#17365a"))[
  Discharging optimizer obligations with PolySolver
]
#v(3mm)
#text(size: 13pt)[A circuit-independent entailment engine and its redesign client]
#v(3mm)
#text(size: 9pt, fill: rgb("#667085"))[
  7 November 2026 · implementation checked at #code("1d9249f") \ 
  Branch: #code("experiment/no-smt-overnight-2026-11-07")
]
#v(5mm)

*Purpose.* This note explains the mathematical contract of PolySolver, gives a
soundness argument for each implemented reasoning rule, and then shows how the
redesign uses that engine to check optimizer passes. The first six sections concern
only polynomials, fields, ranges, definitions, and proof search. Circuit semantics
enter only when the redesign is introduced in @client.

#callout[
  *The boundary.* PolySolver does not know what powdr, an instruction, a bus, a
  memory cell, or a circuit column means. Its client supplies justified premises
  and ranges. PolySolver may conclude only a logical consequence of those inputs,
  under explicitly validated query definitions. An optimizer hint is a proposal
  to prove, never an additional assumption.
]

*Result in context.* On the measured 61-block keccak corpus, every pass direction
in the final report discharges without an SMT call. This uses the explicitly
selected M5 execution/memory model, an independently decoded program ELF, and an
optional architectural zero-register contract that was enabled for the full run.
It is not an unconditional theorem about arbitrary raw circuit dumps. The exact
scope and the run without the architectural contract appear in @evidence.

*Status of the arguments.* The proofs below establish the inference principles
over a prime field. They explain why the implementation's checks are sufficient;
they are not a machine-checked verification of the Python implementation.
Tests, independent finite-field oracles, and the recorded corpus sweep provide
additional implementation evidence.

#pagebreak()
#block[
  #set text(size: 9pt)
  #set par(leading: 0.12em, spacing: 0pt)
  #outline(depth: 2, indent: 1em)
]
#pagebreak()

= The generic contract <contract>

== What an obligation means

Fix a prime $p$ and the field $F = bb(F)_p$. An assignment
$sigma : V -> F$ gives values to a fixed set $V$ of declared variables.
Let $rho(a)$ be the canonical integer representative of $a in F$, so
$0 <= rho(a) < p$. Field arithmetic and arithmetic on these representatives are
different operations. A range is a statement about $rho(a)$.

The trusted generic context is

$ Gamma = (cal(P), cal(R), cal(H)), $

where:

- $cal(P)$ contains polynomial premises $P_i = 0$ over $V$.
- $cal(R)$ contains ordinary ranges $ell <= rho(x) <= u$, with
  $0 <= ell <= u < p$.
- $cal(H)$ contains conditional ranges
  $g != 0 => ell <= rho(e) <= u$, where $g$ and $e$ are polynomials over $V$.

Conditional ranges are part of the contract even though some older module comments
mention only premises and ordinary ranges. The caller must justify all three kinds
of input. Tags name their provenance; a tag does not make an input true.

A query is a polynomial equation $q = 0$, possibly using fresh variables supplied
by query definitions $Delta$. The successful judgment is

$ Gamma ; Delta models q = 0. $

Its meaning is: every assignment to the declared variables satisfying $Gamma$,
extended by the specified definitions, makes $q$ zero. The API returns
#code("Implied") or #code("Unknown"). Unknown means that the implemented rules did
not establish the judgment. It is neither a counterexample nor a satisfiability
answer.

The default modulus is the prime BabyBear modulus
$p = 2013265921 = 15 dot 2^27 + 1$. Generic callers may supply another prime.
Primality is a caller precondition; the constructor does not prove it.
Polynomial expansion, coefficient arithmetic, and certificates use exact integers
reduced modulo $p$, not floating-point arithmetic.

== API: assumptions, proposals, and queries

#raw(
  "add_premise(P, tag)                 # trusted assertion P = 0\n"
  + "add_range(x, lo, hi, tag)           # trusted representative range\n"
  + "add_conditional_range(e,g,lo,hi,t)  # trusted: g != 0 => range(e)\n"
  + "add_solved(x, t, tag)              # PROVE x - t = 0 before rewriting\n"
  + "make_defs(mapping)                 # validate fresh query definitions\n"
  + "implies(q, defs)                   # prove q[defs] = 0, or Unknown\n"
  + "implies_equal(a,b,defs)            # shorthand for implies(a-b,defs)\n"
  + "normal_form(e, defs)              # proposal/indexing helper",
  block: true, lang: "python")

#code("add_premise"), #code("add_range"), and #code("add_conditional_range") extend
the assumptions. They do not verify their circuit-level justification.
In contrast, #code("add_solved") checks an entailment before changing the solved
store. Confusing those interfaces would invalidate the design.

#code("normal_form") helps propose equalities or find matching rows. When a client
needs a value equality, it must obtain the corresponding checked judgment, usually
through #code("implies_equal"). In particular, a zero-equation key that identifies
nonzero scalar multiples must never be used as a value-equality certificate.

Declarations remain fixed for the store. Premises and range inputs mention only
declared variables. A query may also mention variables defined in its validated
definitions. Missing variables, invalid definitions, and unsupported expressions
are rejected or leave the query unknown; they never supply new assumptions.

Registered expression trees and validated definitions remain read-only.
Store changes must use the API. The implementation retains expression references
and caches consequences; externally mutating those trees or private stores would
violate the contract.

== Definitions: a conservative extension <definitions>

Ordinary definitions satisfy three checks.

+ *D1, freshness.* Each defined variable $y$ is outside $V$. It therefore occurs
  in no reference premise, range, or conditional range.
+ *D2, flatness.* A polynomial right-hand side $t_y$ mentions only $V$.
  It cannot depend on another defined variable. The client must flatten
  definition chains before submitting them.
+ *D3, supported meaning.* Supported polynomial expressions expand exactly.
  Generic #code("Opaque") definitions have no interpreted algebraic content;
  queries mentioning them remain unknown. A typed total quotient has the separate
  semantics and rule described in @quotients. Its numerator and denominator must
  also be flat polynomials over $V$.

*Soundness argument.* For any $sigma models Gamma$, define
$sigma^+(y) = t_y(sigma)$ for every polynomial definition. Freshness means the
original assignment is unchanged. Flatness makes the extension well-defined and
independent of definition order. Thus definitions impose no extra restriction on
$sigma$, and

$ q(sigma^+) = q[Delta](sigma). $

Proving the expanded query therefore proves the desired equation about the chosen
extension. Typed total quotients are total functions and have the same extension
property. Arbitrary opaque content is not used to prove equations.

Freshness is essential: from $x = 1$, overriding the already-declared $x := 0$
is not a conservative extension. Treating that override as an extra equality would
make the assumptions inconsistent and could manufacture a proof.
Such a definition is rejected. Definitions are choices of values for new variables,
not a mechanism for overriding reference values.

Definitions must be made for the current declared namespace and modulus, using
#code("make_defs") on the current store. #code("implies") also checks the variable
table's ownership identifier; that check alone is not permission to reuse
definitions with a different declared namespace or field. They remain valid when the reference store
gains proved solved equations, because the right-hand sides are reduced on use.

#impl("src/polysolver/solver.py", "make_defs; implies; _expander")
#impl("src/polysolver/defs.py", "Defs; Opaque; Quotient")

== The store invariant <store-invariant>

The implementation maintains two derived stores:

- #"Dom": an interval for a variable and, optionally, an explicit finite set
  of possible field values.
- #"Sol": proved equations $x = t$. A stored right-hand side contains no
  currently solved variable; later substitutions are composed into earlier ones.

The central invariant is

$ sigma models Gamma =>
  (sigma models "Dom" and sigma models "Sol"). $

Consequently, rewriting a premise or query with Sol preserves its value in every
model of the trusted inputs. A store update must preserve this invariant.
A successful query rule must be valid under it.

An explicit finite domain is different from a broad interval. Although every
interval over a finite field is mathematically finite, the enumerators use only
small, explicitly established value sets. A byte interval need not trigger
enumeration of 256 data values.

= Maintaining the store <propagation>

== Domain intersection and collapse

*Rule.* If the current domain of $x$ is $D$ and a sound rule establishes
$x in D'$, replace it by $D inter D'$. A domain consisting only of $v$ permits
the equation $x = v$ to enter Sol.

*Soundness argument.* Every model is already in both sets, hence in their
intersection. If the intersection is a singleton, every model gives $x$ that value.
Substituting the constant consequently preserves every premise and query.

An empty intersection proves inconsistency mathematically, but the ordinary
propagation policy does not exploit it to discharge arbitrary queries: it retains
the old domain and declines that update. This is a policy choice, not a requirement
of classical logic.

#impl("src/polysolver/solver.py", "_narrow_domain; _substitute_pins")

== Rule D: roots of a one-variable premise <rule-d>

*Hypotheses.* A reference premise, after proved substitutions, has the form

$ c product_(i=1)^k (a_i x + b_i) = 0, quad c != 0, quad a_i != 0. $

*Conclusion.*

$ x in { -b_i / a_i : 1 <= i <= k }. $

*Soundness argument.* A field has no zero divisors. If every displayed factor
were nonzero, their product would be nonzero. Some $a_i x + b_i$ is therefore zero,
which gives its stated root because $a_i$ is invertible.

Nonzero constant factors may be ignored. A zero factor makes the entire premise
tautological and gives no root information. The implementation recognizes written
products of linear factors, plus basic expanded pin/Boolean forms; it does not
perform unrestricted factorization.

For example, $x - 7 = 0$ pins $x$ to $7$.
The premise $x(x-1)=0$ yields $x in {0,1}$, while
$x(x-1)(x-2)=0$ yields $x in {0,1,2}$.
The proof uses only field algebra, not a notion of a flag.

#impl("src/polysolver/solver.py", "_rule_d; _factor_roots")

== Rule O, group part: exactly-one sets <rule-o>

*Hypotheses.* The variables have canonical representatives in $[0,1]$,
and a reference premise is

$ sum_(i=1)^n x_i = c, quad c in {0,1}, quad n < p. $

*Conclusion.* For $c=0$, all members are zero. For $c=1$, exactly one member
is one. A singleton is pinned immediately.

*Soundness argument.* Each representative is an integer zero or one.
Their sum lies in $[0,n] subset [0,p-1]$. Equality modulo $p$ to $c$ is therefore
ordinary integer equality. The claimed conclusions follow from a sum of
nonnegative integers being zero or one.

The bound $n < p$ is necessary: $p$ members all equal to one sum to zero in the
field. The implementation's expansion limit is required to be below $p$,
which supplies this bound for accepted group shapes.

== Rule O, selector part

*Hypotheses.* $J$ is a proved exactly-one set, and another premise has the form

$ w_0 + sum_(j in J) w_j x_j = 0. $

Weights of absent members are zero.

*Conclusion.* A member $j$ with $w_0 + w_j != 0$ cannot be the active member,
so $x_j=0$. If only one member can remain active, it is one.

*Soundness argument.* In every model exactly one member, say $j$, is one.
The left-hand side evaluates in the field to $w_0+w_j$. A nonzero result is
incompatible with the premise. This argument needs no integer no-wrap bound on
the weights; the exactly-one property has already been proved.

The group index is a search accelerator. The rule rereads and validates the group
premise and the Boolean domains rather than trusting a stale index entry.

#impl("src/polysolver/solver.py", "_rule_o; _rule_o_selector; _is_group")

== Rule C: values fixed in every finite fit <rule-c>

Let $Z$ be variables with proved finite sets $D_z$, and let $cal(Q)$ be any selected
subset of reference premises whose variables are all in $Z$. Define

$ "Fit" = { a in product_(z in Z) D_z : forall Q in cal(Q), Q(a)=0 }. $

*Rule.* If Fit is nonempty and every fit gives $z$ the same value $v$, conclude
$z=v$.

*Soundness argument.* Every actual reference model restricts to a member of Fit.
A value common to every such member is consequently the value in every actual
model. Omitting a reference premise enlarges Fit, so it can lose a proof but cannot
create a false one.

The enumerator can establish universality by finding a fit with $z=v$, then
exhaustively ruling out every fit with $z != v$. Merely observing that an initial
sample agrees is insufficient. On a budget limit, #code("GaveUp") may retain
values whose universal checks were already completed; it never treats a partial
enumeration as exhaustive. #code("NoSolution") is counted but does not pin
arbitrary values.

C changes the store; it is not the general query-by-cases rule.
Its current scheduling policy starts a search after a proposed equation is rejected
when the left-hand side is unsolved and has exactly #code("case_split_trigger") values, three by
default. The reached finite component may contain domains of other sizes.
The trigger and search ordering are policies, not soundness premises.

#impl("src/polysolver/enumeration.py", "fixed_values")
#impl("src/polysolver/solver.py", "_rule_c; _rule_c_group; _starts_search")

== Checked equations and substitution <rule-sub>

*Rule.* A caller proposes $x=t$, with $t$ over declared reference variables.
First prove $Gamma models x-t=0$. Only then install the solved equation.
A new solved right-hand side must not contain its own left-hand side.

*Soundness argument.* The newly installed equality already holds in every model
of the store's trusted inputs. Replacing $x$ by $t$ in another expression preserves
its value in each model. Composing the replacement into older solved right-hand
sides preserves their equalities by transitivity.

This is the distinction between an optimizer hint and a new premise. A hint can
suggest an excellent orientation or a useful constant, but its origin never
justifies the equality. The same check is used for aliases proposed by the
redesign's equality, factor, and source-definition helpers.

The queue processes consequences before retrying waiting equations.
New pins, narrower domains, and substitutions can make an earlier rejected
proposal provable. Scheduling affects discovery and cost, not the invariant.
All substitutions are computed before installation, so an expansion-limit failure
does not leave a partly rewritten store.

#impl("src/polysolver/solver.py", "_check_solved; _substitute; _run_queue")

== Generic interval propagation, B <rule-b>

The optional #code("BoundPolySolver") subclass is also circuit-independent.
Its additional rule starts from a linear field equation and proved domains.
Choose a nonzero scalar $lambda$ and signed integer representatives of the
scaled coefficients. Let

$ A(x) = k + sum_i a_i rho(x_i), quad A(x) in [L,U]. $

*Rule.* If $-p < L <= 0 <= U < p$, the field premise implies the integer equation
$A(x)=0$. For a term $a_j rho(x_j)$, if the remaining terms range over $[l,r]$,
then

$ -r <= a_j rho(x_j) <= -l. $

Integer ceiling/floor division, with the correct sign of $a_j$, gives a narrower
interval for $x_j$.

*Soundness argument.* Field equality says $A(x)$ is a multiple of $p$.
Zero is the only such multiple in the strict window $(-p,p)$.
Solving the resulting integer equality against an interval overapproximation of
the other terms cannot exclude an actual solution.

For a proved exactly-one group, a weighted group sum has range between the
minimum and maximum possible active weights, rather than the sum of independent
Boolean intervals. Overlapping groups are safe because every written term is
assigned to at most one group; dropping correlations only widens the interval.
Members whose weights cannot fit the required interval can be pinned to zero.

Scaling is a search device: inverse coefficients often expose a small integer
equation hidden by large field coefficients. Every chosen scale is a field unit.
No-wrap tests must be repeated for the scaled equation. A modular equation is
never read as an integer equation just because its syntax looks like arithmetic.

#impl("src/polysolver/bounds.py", "linear_bounds; BoundPolySolver._propagate_premise")

== Expression intervals and Boolean intervals

*Expression interval rule.* Evaluate a polynomial with signed coefficient lifts
and interval bounds for nonnegative canonical variable representatives.
This gives an integer lift interval $[L,U]$. If

$ floor(L/p) = floor(U/p) = k, $

then its canonical field value is in $[L-k p,U-k p]$.

*Soundness argument.* Every possible integer evaluation lies in that one residue
slab. Subtracting $k p$ gives exactly its canonical representative.
Intervals that cross a slab boundary are left unknown. Interval arithmetic
overapproximates correlations between repeated variables, which only loses precision.
The helper checks the corresponding value identity and carries its support.

*Boolean interval rule.* If the generic query engine proves $e(e-1)=0$,
then $rho(e) in [0,1]$. In a field, one of the two factors is zero.
This applies to a compound expression as well as to a variable.

#impl("src/polysolver/bounds.py", "interval; boolean_interval")

= Algebraic query rules <algebraic>

== Polynomial normal forms and two different keys

Sparse polynomials map monomials to coefficients modulo $p$.
Collecting like terms, multiplying monomials, and substituting proved equalities
preserve evaluation. Expansion is exact within its resource limit.

A *value normal form* retains the coefficients and represents an expression's
value. A *zero key* normalizes a nonzero polynomial by a nonzero leading
coefficient. Equal zero keys identify nonzero scalar multiples, which have the
same zero set. The zero polynomial has its own key.

This distinction matters outside equations. The polynomials $x$ and $2x$ may
have the same zero key, but their values need not be equal.
A lookup argument $x$ cannot be replaced by $2x$ merely by comparing zero keys.
The checked value query is $x-2x=0$.

#impl("src/polysolver/poly.py", "expand; substitute; zkey")

== Rule T: an identically zero query

*Rule.* If the query, after valid definitions and proved substitutions, expands
to the zero polynomial, conclude $q=0$.

*Soundness argument.* Every coefficient is zero modulo $p$, so the polynomial
evaluates to zero at every assignment. Examples include $x-x$ and the expansion
of $(x+y)^2-x^2-2x y-y^2$.

Opaque definitions are screened before ordinary expansion. The implementation
can therefore conservatively return unknown even for a tautology written using
an opaque variable. It does not infer facts by inspecting opaque content.

== Rule N: scalar-normalized premise equality <rule-n>

*Hypothesis.* The query and a rewritten reference premise have the same nonzero
zero key.

*Conclusion.* $q=0$.

*Soundness argument.* There is a field unit $c$ such that $q=c P_i$ as
polynomials. The premise gives $P_i(sigma)=0$ in every model, hence
$q(sigma)=c dot 0=0$.

This is an exact polynomial identity, not equality at a few sampled points.
A nonzero constant query is deliberately declined.

#impl("src/polysolver/solver.py", "_rule_n")

== Rule M: an exact polynomial multiple <rule-m>

*Hypothesis.* A selected nonzero, nonconstant premise and a proposed polynomial
$h$ satisfy the checked identity

$ q = h P_i. $

*Conclusion.* $q=0$.

*Soundness argument.* Evaluate the identity at any reference model.
Since $P_i=0$, the product is zero regardless of $h$.

The bounded division procedure searches for $h$, then independently multiplies
it back and compares coefficients with $q$. Remainders, expansion limits,
or a failed product check produce no proof. Its monomial-order heuristics do not
need to be complete.

For example, $x-y=0$ implies $z(x-y)=0$ even if the latter is absent from the
premise list. M permits a polynomial multiplier, unlike L's field-constant
coefficients.

#impl("src/polysolver/solver.py", "_rule_m")
#impl("src/polysolver/divisibility.py", "exact_quotient")

== Rule L: an exact constant-coefficient span <rule-l>

*Hypothesis.* A coefficient certificate establishes

$ q = sum_(i in I) c_i P_i, quad c_i in F. $

*Conclusion.* $q=0$.

*Soundness argument.* Every summand is zero in every reference model.
Adding the identities preserves zero. Monomials, including nonlinear monomials,
are treated as coordinates for Gaussian elimination; they are never assumed
independent as values of field variables.

For example, $x-y=0$ and $y-z=0$ imply $x-z=0$ with coefficients $(1,1)$.
Likewise, elimination can combine equations involving $x y$ as a coordinate.
It does not silently multiply a premise by a variable to enlarge the span.

Search is bounded and follows a selected premise component. The returned
combination is recomputed against the original input rows before acceptance.
Discarded rows only reduce the span that can be proved.

#impl("src/polysolver/solver.py", "_rule_l; _linear_verdict")
#impl("src/polysolver/linear.py", "Span.solve; verify")

== Nonzero-factor cancellation <rule-cancel>

*Hypotheses.* A written premise factors as $P_i=F_1 dots F_k G=0$.
For each factor to be cancelled, proved domains give an integer lift interval
for some unit multiple of $F_j$ containing no multiple of $p$.
An exact product check establishes that $q$ is a polynomial multiple of $G$.

*Conclusion.* $q=0$.

*Soundness argument.* An integer lift with no multiple of $p$ proves the factor
nonzero in the field. A product of these nonzero factors is invertible, so the
premise forces $G=0$. The checked multiple then forces $q=0$.
Choosing a nonzero scalar multiple of a factor does not change its zeros.

An interval may lie outside the canonical slab: the required test is that it
contains no integer congruent to zero modulo $p$, not merely that its endpoints
are nonzero. The implementation declines the case in which every residual factor
is cancelled and only inconsistency would remain.

#callout[
  *Byte carry example.* Let $a,b in [0,255]$, with $p>511$, and
  $Delta=a-b$. From $Delta(Delta-256)=0$, the lift of the second factor lies in
  $[-511,-1]$, so that factor is nonzero in $F$.
  Consequently $Delta=0$ and $a=b$. If a Boolean carry was written as
  $Delta/256$, unit scaling exposes the same small factors.
]

#impl("src/polysolver/nonzero_factor.py", "cancel_nonzero_factors")

== Rule S: a gated no-wrap sum split <rule-s>

*Hypotheses.* A reference premise is

$ G dot sum_i c_i x_i = 0, $

where zero-coefficient terms are omitted and all remaining $x_i$ have
nonnegative canonical ranges $[ell_i,u_i]$.
For a field unit $lambda$, let $b_i=rho(lambda c_i)>0$ for the nonzero
coefficients. The checked bound is

$ sum_i b_i u_i < p. $

*Conclusion.* $G x_j=0$ for every displayed summand.

*Soundness argument.* Fix a reference model. If $G=0$, the conclusion is immediate.
Otherwise the field has no zero divisors, so the weighted sum is zero.
Its chosen integer lift is a nonnegative integer strictly below $p$ and congruent
to zero; it must be zero. Every nonnegative summand $b_i rho(x_i)$ is then zero.
Since $b_i>0$, each $x_i=0$, proving $G x_j=0$.

The implementation tries a few unit scalings: the written sum, its negative, and
normalizations by its nonzero coefficients. Finding any scale with the strict
bound is sufficient. It does not require the original coefficients to be small.

For four bytes and $G=1-c$, the bound is $4 dot 255 < p$:

$ (1-c)(a_0+a_1+a_2+a_3)=0 => (1-c)a_j=0. $

The strict bound cannot be weakened to $<=p$.
Over $bb(F)_7$, $6+1=0$ while both terms are nonzero.
Nor may arbitrary signed summands be split without a suitable common lift.

#impl("src/polysolver/solver.py", "_rule_s; _no_wrap")

= Finite parameters and bounded roots <finite>

== Rule F: symbolic identities in every finite fit <rule-f>

Partition the variables relevant to a query into finite parameters $A$ and
remaining symbolic data $Z$. Choose finite-only source premises $cal(Q)$ and
form the complete fit set

$ E = { a in product_(v in A) D_v : forall Q in cal(Q), Q(a)=0 }. $

*Rule.* If $E$ is nonempty, its enumeration is complete, and

$ forall a in E, quad q(a,Z) equiv 0 $

as a formal polynomial in $Z$, conclude $q=0$.

*Soundness argument.* Every reference model has a parameter restriction
$a in E$. The specialized query is the zero polynomial, so it vanishes at that
model's remaining data values. The proof is universal over the data; it does not
enumerate or guess their values.

For example, if $b in {0,1}$, then $b(b-1)x=0$ for every field value of $x$.
F checks the coefficient identity in both cases of $b$ without examining $x$.
Coupling premises can make the fit set substantially smaller than the raw
Cartesian product.

F is different from C. C discovers values fixed across fits and updates Dom.
F can prove a query even when no parameter is fixed. It checks the entire reduced
query in each fit. A nonzero specialization is not proved just because some
unexamined mixed data equation might imply it.

The ordinary cap is 4,096 raw cases and at most 64 parameters.
A capped or empty fit set gives no F proof. Relevance selection and omitted
premises only overapproximate possible reference restrictions.

#impl("src/polysolver/finite_query.py", "finite_fits; reduce_parameters; identity_on_fits")
#impl("src/polysolver/solver.py", "_rule_f; _finite_context")

== Rule U: uniqueness from two finite-root forms <rule-u>

Two source products establish finite root forms. Within each product, its
two factors must have proportional nonconstant parts; proportionality between
the two different products is not required. They establish

$ L_1 in R_1, quad L_2 in R_2, $

where $R_1$ and $R_2$ are finite root sets. Check the exact polynomial identity

$ L_1 - beta L_2 = alpha q, quad alpha != 0. $

It follows that every reference value of $q$ is in

$ V_q = { (r_1-beta r_2)/alpha :
    r_1 in R_1, r_2 in R_2 }. $

*Rule.* Independently rewrite $q$ using checked identities from source equations.
For every complete finite parameter fit, bound an integer lift of the rewritten
query. If those intervals exclude every nonzero member of $V_q$ modulo $p$,
conclude $q=0$.

*Soundness argument.* The root argument puts the actual query value in $V_q$.
The independent interval argument excludes all members except zero.
Their intersection therefore contains only zero. Every rewrite identity is checked,
so the interval bounds the same field value as the original query.

The interval test for excluding $v in F$ is

$ [L,U] inter {rho(v)+k p : k in ZZ} = emptyset. $

Checking only whether the canonical value $rho(v)$ lies between the endpoints
would be unsound when the integer lift crosses other residue slabs.

The root forms need not be affine in every data variable. A common nonlinear base
can cancel in the exact difference. Similarly, a source equation used to isolate a
variable is linear in that isolated variable, but its right-hand side can be
polynomial.

#callout[
  *Example over $bb(F)_101$.* Suppose
  $(x-z)(x-z-16)=0$, $(y-z)(y-z-16)=0$, and $x,y in [0,3]$.
  Then $x-y in {0,16,-16}$ in the field, but its integer lift is in $[-3,3]$.
  This interval excludes every representative of $16$ and $-16$, so $x=y$.
  With bounds widened to $[0,20]$, $z=0$, $x=0$, $y=16$ is possible;
  the narrower bounds are a real proof premise.
]

The direct implementation requires $0 in V_q$, a complete nonempty fit set,
and at least one fit interval that permits zero modulo $p$. It need not permit
zero in every fit; an interval may rule out a fit's support entirely.
It handles two linear query terms with no constant.
It limits root-pair proposals, rewrite combinations, finite fits, and interval
work. It also declines wholly detected infeasible fragments rather than using an
empty overapproximation as a proof of everything.

== Hierarchical U: a theorem-substituted source view

For a four-term affine query, the implementation may propose a two-term partial
equation $H=0$. It first proves $H$ by direct U, derives an alias from it,
and substitutes that proved alias into a read-only view of the source context.
It then proves the remaining two-term query and checks the exact decomposition

$ q = H + q_"remaining". $

*Soundness argument.* $H=0$ is already a theorem of the original context.
The source view therefore holds in every original model, and the second theorem
holds there as well. Adding the two zero equalities proves $q=0$.
The alias is not an unchecked premise, and the caller's store is not mutated.

This is useful for radix decompositions: prove a lower-level alias first, then
use it to expose an upper-level uniqueness argument rather than bounding a
large radix expression in one step.

#impl("src/polysolver/uniqueness.py", "_two_variable_uniqueness; bounded_uniqueness; _AliasView")
#impl("src/polysolver/solver.py", "_rule_u")

== Bounded root cases: one wide variable, exact roots <rule-roots>

*Hypotheses.* Enumerate complete fits of proved finite parameters.
In each fit, a selected source product has at most one remaining non-finite
variable $x$. Every nonconstant factor is linear in $x$.

*Rule.* Compute the exact field roots of those factors. Filter them through
$x$'s proved canonical interval and optional finite domain.
If the reduced query is zero at every feasible root in every fit, conclude $q=0$.

*Soundness argument.* In any reference model, its finite parameters occur in a
covered fit. If no factor becomes identically zero, the source product can vanish
only at one of the computed roots. Domain filtering cannot remove the model's
actual value. The checked query value at that root is zero.

If a factor becomes identically zero in a parameter fit, that product imposes no
restriction on $x$. The implementation then requires the reduced query to be
identically zero, instead of pretending that the fit has no roots.
Unsupported nonlinear factors decline. If no feasible support remains anywhere,
the rule declines rather than using vacuity.

#callout[
  *Example without wide-value enumeration.* In $bb(F)_101$, take
  $b in {0,1}$, $x in [0,20]$, and
  $(2x+b-8)(2x+b-9)=0$.
  With $b=0$, the roots are $4$ and $55$; with $b=1$, they are $54$ and $4$.
  The domain keeps only $x=4$ in both cases. Thus $x-4=0$.
  The proof computes four roots; it does not enumerate the data range.
]

Current query shapes are affine and contain at most three variables.
The normal search caps include 64 source premises, eight factors and 128 raw
parameter cases. A failed or capped search gives no judgment.

#impl("src/polysolver/root_cases.py", "bounded_root_cases")
#impl("src/polysolver/solver.py", "_rule_roots")

== Rule CR: conditional ranges in isolated finite branches <rule-cr>

A conditional range is a generic logical input

$ g != 0 => ell <= rho(e) <= u. $

It does not give an unconditional range when activity is unknown.

*Rule.* Enumerate a complete finite parameter fit set. In each fit:

+ Substitute its finite values into selected source premises and the query.
  All remaining data stay symbolic.
+ Activate only conditional ranges whose reduced gate is a nonzero constant.
+ For an active ranged expression, introduce a fresh local proxy $t=e$ and give
  $t$ the justified interval.
+ Prove the reduced query with an independent bounded polynomial solver, or
  exclude the branch by a checked contradiction.

*Soundness argument.* Every actual reference assignment belongs to one of the
covered fits. In that branch, each activated conditional premise has a true gate,
so its range holds. Giving a fresh proxy the expression's value is a conservative
extension. All local source premises and inherited domains consequently hold.
A local proof gives the query for that assignment.

A branch is excluded only if a checked source polynomial's lift cannot be zero
modulo $p$, or an exact linear-span certificate proves $1=0$ there.
Such a branch contains no actual reference model. If all branches are excluded,
the implementation declines; it does not use an entirely inconsistent fragment
to accept arbitrary goals.

Each local solver has independent declarations, domains, substitutions and caches.
Its assumptions never become unconditional facts in the parent store.
The current limits are 64 fits, 128 selected rows and 32 conditional ranges.
Omitted rows or unactivated conditions weaken a branch and can only lose proofs.

The important separation is that CR does not recognize a lookup or a byte.
It uses the logical conditional-range inputs supplied by its caller.

#impl("src/polysolver/conditional.py", "conditional_range_proof; _contradiction")
#impl("src/polysolver/solver.py", "add_conditional_range; _rule_cr")

= Total quotients and witness proposals <quotients>

== Rule Q: total field division, including zero

A typed fresh definition has the mathematical meaning

$ f = "Q"(n,d) =
  cases(n / d & "if" d != 0, 0 & "if" d = 0). $

This is field division with a specified zero-denominator value.
It is not integer division and not an unconstrained opaque expression.
The numerator and denominator are flat polynomials over the declared variables.

The query must be affine in exactly one such quotient:

$ q = A f + B. $

*Rule.* Establish both:

$ Gamma and d != 0 models A n + B d = 0, $
$ Gamma and d=0 models B=0. $

*Soundness argument.* If $d != 0$, substitute $f=n/d$:

$ q = (A n + B d)/d = 0. $

If $d=0$, totality gives $f=0$, so $q=B=0$ by the second branch.
These are exhaustive cases, so the original query follows.

When the reduced denominator is not identically zero, the current implementation
asks for the cleared numerator unconditionally. This is stronger than proving it
only when $d != 0$ and can miss a valid proof, but cannot produce a false one.
If the denominator is identically zero, the impossible nonzero branch is skipped;
only $B=0$ is required. A nonzero constant denominator instead eliminates the zero
branch. In particular, $"Q"(n,0)=0$ even when $n != 0$.

Clearing denominators alone is insufficient. For $n=1$ and $d=0$, the proposed
identity $d f-n=0$ is false: its value is $-1$.
This is why the zero branch is mandatory.

Q forks the already-justified source store, adds $d=0$ only in the local fork,
and proves the remaining goal there. The fork copies conditional ranges too.
No local premise, narrowed domain or cached verdict leaks into the parent.
Local assumption tags are discharged when the two cases are joined.

#impl("src/polysolver/defs.py", "Quotient")
#impl("src/polysolver/quotient.py", "implies_quotient; _fork")

== Zero-sum consequences inside the quotient branch

The zero branch may gain useful consequences from the written denominator.
Suppose its integer lift is a sum of same-sign terms, each with a justified
interval, and the sum of their maximum absolute magnitudes is strictly below $p$.
From $d=0$, each term is then zero. A written square $u dot u=0$ further implies
$u=0$ over a field.

*Soundness argument.* The sum is congruent to zero and has absolute magnitude
below $p$, so its lift is integer zero. Same-sign summands cannot cancel each other;
each must vanish. The square conclusion uses the field's lack of zero divisors.
These consequences are justified before being added to the local branch.

For example, four squared byte differences have total bound
$4 dot 255^2 = 260100 < 2013265921$.
Their zero sum forces each difference to zero.

There is no general finite-field sum-of-squares rule.
Over $bb(F)_5$, $1^2+2^2=0$ with both terms nonzero.
The integer-lift and strict-bound checks are the reason the restricted rule is sound.

#impl("src/polysolver/quotient.py", "nowrap_parts; _solve_linear_zero")

== Witness search is a client, not an extra axiom <witness-search>

The polynomial package also offers witness-suggestion helpers.
They can read a candidate shape

$ sum_i a_i u_i + c $

and a source premise such as

$ f sum_i a_i + c = 0 $

to propose $u_i := f$. If the source uses squared coefficients instead, a proposal
$u_i := f a_i$ may fit.

*Soundness argument for accepting a proposal.* Construct valid fresh definitions,
substitute the proposed terms, and ask the ordinary query engine to prove every
selected target. The shape match itself proves nothing.
The redesign subsequently checks all other obligations under that same mapping.

Linear-root guesses, constant guesses and source-definition orientations have
the same status: they suggest a term or an equation; they do not add a reasoning
axiom. A failed guess or an opaque recipe reduces completeness.

The inverse-marker repair illustrates this distinction. New source facts may make
some coefficients $a_i$ identically zero. Choosing zero for their corresponding
$u_i$, then searching the remaining coefficients, is permitted; the complete
original set of target equations is still checked before acceptance.

#impl("src/polysolver/witness.py", "linear_root; find_witness; find_uniform_witness")
#impl("src/redesign/mapping.py", "_partial_witness")

= Soundness of the combined engine <engine-theorem>

== Inductive soundness theorem

Assume:

+ $p$ is prime, arithmetic/expansion are implemented correctly, registered
  expressions remain read-only, and the client supplies the intended trusted
  generic context $Gamma$.
+ Query definitions are valid for the current namespace, variable table and field.
+ Every installed Dom or Sol update satisfies its rule's hypotheses.
+ Each successful query rule checks its stated certificate or exhaustive cases.

Then every #code("Implied") answer satisfies the judgment in @contract.

*Proof.* Initially there are no unjustified derived facts. Domain intersection,
D, O, C and interval propagation preserve the store invariant by their arguments
above. Collapse and checked equations preserve Sol and hence rewriting.
Induction over store updates establishes @store-invariant.
For a query, definition expansion preserves its interpretation. Each algebraic,
finite-fit, bounded-root or quotient rule proves the rewritten query in every
model of $Gamma$. Sound substitutions and definitions then give the original
query. Local forks are joined only by exhaustive cases. This proves the claim.

The theorem separates a small logical argument from search completeness.
There is no claim that the implemented rules decide all polynomial entailments
over a finite field. In particular, formal polynomial normalization does not
generally quotient by $x^p-x$ to decide equality of all polynomial functions.

== Scheduling, caches, and resource limits

The ordinary query order is N, M, nonzero-factor cancellation, optional L, S,
F, U, CR, then bounded root cases. Typed quotient queries are intercepted before
ordinary polynomial expansion. F, U and CR are disabled during the bulk
checked-equation work list; cancellation and bounded roots remain available.
Changing this order changes cost and which successful rule is reported, not what
that rule is entitled to conclude.

A positive cached theorem remains true when the trusted context grows.
Premise expansions, factor expansions and source indices must reflect the current
proved substitutions. Unknown answers are invalidated when stronger facts may
unlock a proof. Branch-local caches are never shared with an unconditional context.

Limits bound expansion, row selection, sparse elimination, finite cases, matching
proposals and interval work. Hitting a limit means unknown or a smaller proved
fragment. In particular:

- An incomplete fit enumeration is not treated as complete.
- A surviving fragment assignment is not a full-system counterexample.
- C may retain universally proved pins established before its budget expired.
- CR may exclude individual branches using exact contradiction certificates.
- The policy declines entirely empty finite fragments instead of using vacuity
  to report a successful general query.

These distinctions matter more than the numerical values of the limits.

== What an exported verdict does and does not certify

#code("Implied") records a rule name and supporting premise/range/solved tags.
Division and span certificates are checked internally, but not every exact
certificate is retained as a self-contained exported proof object.
#code("solved_log") records acceptance verdicts for proposed aliases.
These are useful provenance records; tags alone are not a proof term for an
independent proof assistant.

There is also a known attribution limitation: in the profile comparison,
forty successful queries lack full transitive attribution through later
back-substituted aliases. Their successful checked replay and selected context
are recorded, but no minimal-dependency claim is made. The document does not
turn this metadata into a stronger certificate claim than the implementation supports.

#pagebreak()
= The redesign as a client <client>

== The two proof obligations at the boundary

For the current direction, let $R$ be the reference circuit and $C$ the candidate.
Let $H_R(x)$ express the reference's algebraic constraints, valid lookups, selected
admissibility/profile contracts, and the relevant activity convention.
The client builds a generic source context $Gamma_R$.

Reference-side abbreviations may add auxiliary declared variables $U$.
The client supplies a total extension $xi(x)$ giving those variables their
intended expression values. The first boundary obligation is

$ H_R(x) => Gamma_R(xi(x)). $

The client next constructs a single candidate witness $w(xi(x))$ and generates
a family of goals $cal(O)$. Write their conjunction as

$ "Goals"(x) = and_(O in cal(O)) O(xi(x),w(xi(x))). $

The second boundary obligation is adequacy under the reference contracts:

$ H_R(x) and "Goals"(x)
    => "CandidateGoals"_C(w(xi(x))) and "IO"_M(x,w(xi(x))). $

Here CandidateGoals means the candidate equations and lookup facts, together with
the declared local interface checks. IO refers to the selected M5 relation after
certified removal of interior events. This is a local statement, not the separate
global VM legality-transport theorem.

PolySolver proves the polynomial members of $cal(O)$ from $Gamma_R$.
Other members, such as membership in an independently decoded program table, have
separate client-side checks. The client must justify these checks too.

*Composition argument.* A reference run gives a model of $Gamma_R$ by the first
boundary obligation. The generic solver theorem and the client checks establish
every member of $cal(O)$ under the same $w$. Adequacy gives the candidate local
goals and interface relation. Thus the exhibited witness proves

$ forall x, H_R(x) =>
    exists y, "CandidateGoals"_C(y) and "IO"_M(x,y). $

If a client asserts a false circuit fact as a premise, the generic solver can
still be perfectly sound relative to that false input. This is why the source
compiler and the polynomial engine have separate proof obligations.

== Direction and polarity

#table(
  columns: (1fr, 1fr, 1fr), inset: 6pt, stroke: 0.4pt + luma(75%),
  table.header([*Direction*], [*Reference premises*], [*Candidate goals*]),
  [Completeness], [Before], [After under its witness],
  [Soundness], [After], [Before reconstructed under its witness],
)

Candidate equations are never installed merely to help prove themselves.
Candidate-only consequences, such as a range suggested by the optimized circuit,
also cannot narrow the reference store without an independent source justification.
The same polarity rule applies to table facts, memory forwarding, and execution links.

Choosing a witness is sound because a successful fixed-witness implication is
stronger than the existential statement. A poor witness can make a true
existential refinement unprovable; it cannot make a false refinement true.

The entire candidate must use the same witness. Proving one constraint with
$y=0$ and another with $y=1$ does not prove that there exists one candidate
assignment satisfying both.

== Building and checking the mapping

The initial mapping uses identity for shared columns, then recorded derivations
and composed substitutions for candidate-only columns. Missing values can come
from permitted read witnesses or checked witness search. Soundness can reconstruct
dropped variables using constants or inverse-gadget witnesses.

Recorded formulas are choices of candidate values, not reference assumptions.
Completeness preserves the recorded meaning of introduced columns and checks any
extra definitions. Unsupported formulas remain opaque unless a supported typed
meaning or an explicitly verified piecewise witness is available.

The client also proposes useful *source* aliases:

- Small affine equalities orient existing source equations.
- Explicit nonlinear definitions isolate an output and propose its polynomial value.
- Small affine factors propose a zero factor only when a generic proof can justify it.

Every such equation goes through #code("add_solved_all").
The proposals expose finite parameters and carry chains to existing rules; they
do not add circuit-specific reasoning to PolySolver.
The client may separate their counters from optimizer hint counters while retaining
the acceptance log.

#impl("src/redesign/mapping.py", "completeness_mapping; soundness_mapping")
#impl("src/redesign/affine.py", "close_affine_equalities; close_factor_equalities")
#impl("src/redesign/source_definitions.py", "check_source_definitions")

== Reference lookups become justified generic inputs

A stateless lookup has the logical meaning

$ mu != 0 => "Table"_b(a_0,dots,a_k). $

The redesign, not PolySolver, knows what the chosen table means.
For a proved active source range lookup, its argument gets the appropriate range.
For unknown activity, the client may register the corresponding conditional range.
Inactive lookups give no unconditional data bound.

If an argument is a compound expression $L(x)$, a reserved fresh reference
abbreviation $u=L(x)$ lets the engine receive an ordinary variable range.
For any actual source assignment choose $u=L(x)$; this extends the assignment
without restricting it. The equality and range are justified by the source lookup.
These declared reference auxiliaries are different from fresh candidate Defs.

Configured tuple-table dimensions come from validated declarations.
There is no universal tuple-size default. A changed or malformed table environment
remains an obligation even if two lookup expressions look identical.
The client similarly justifies byte, bitwise and XOR facts using the selected table
semantics. Those facts reach PolySolver only as polynomials or ranges.

*Transfer to a candidate lookup.* The following client principles are sound:

+ If the candidate multiplicity is proved zero, its lookup is inactive.
+ A source lookup can be reused when activity transfer and all argument value
  equalities are proved. Equal multiplicities are a sufficient activity test.
+ A fully known tuple can be checked directly against the selected table.
+ A symbolic table identity can be used only after its table-specific hypotheses,
  such as byte bounds and gate conditions, have been checked.

For transfer, fix any reference assignment with an active candidate lookup.
Activity transfer supplies an active source lookup. The source tuple is a table
row, and proved value equalities make the candidate tuple that same row.
This is ordinary predicate congruence; the generic engine need not interpret Table.

These client checks explain why “all obligations without SMT” does not mean that
PolySolver internally decodes instruction tables or proves table membership
without a semantic provider.

#impl("src/redesign/adapter.py", "reference_solver; _close_lookup_ranges; _conditional_lookup_ranges")
#impl("src/redesign/lookup_rows.py", "LookupRows")
#impl("src/redesign/sweep.py", "sweep; _by_tables_or_congruence")

== Reference closure remains a sequence of justified steps

Reference preparation interleaves source constraints, proved aliases, table ranges,
execution-contract equations, certified read facts and optional architectural facts.
Each stage preserves $H_R => Gamma_R$ for the extended source assignment.
Freshly active receives can gain the already-selected receive-byte bounds.
New aliases can expose a later read-from edge or a later arithmetic limb.

The implementation repeats this monotone preparation with finite iteration caps.
It need not discover every consequence. Reaching the cap loses proof power;
it never asserts that an unproved fixed point has been reached.

The generic engine sees a sequence of ordinary, justified inputs and checked
proposals. It does not inspect pass names to decide which source fact to trust.

#impl("src/redesign/interface.py", "_reference; check_with_interface")
#impl("src/redesign/reference_reads.py", "compile_reference_reads")

= Discharging the stateful interface <m5>

== Gated field equality is the basic goal

For a kept pair of interactions, let the reference multiplicity be $mu_R$ and
the candidate multiplicity under the mapping be $mu_C[w]$. The goals are

$ mu_R - mu_C[w] = 0, $
$ mu_R dot (a_(R,j)-a_(C,j)[w]) = 0 quad "for each field" j. $

*Soundness argument.* Equal multiplicities make activity agree. If the common
multiplicity is nonzero, it is invertible in the field, so every tuple field is
equal. If it is zero, its payload contributes no active interaction and need not
match.

Multiplicity, address space and pointer are request/computation fields and remain
goals. Every field of a send is computed. The execution exit PC and timestamp are
computed too. Nothing about their name makes them source assumptions.

The supplied fields are memory receive data and previous timestamp, and the
execution entry PC and timestamp. A genuinely fresh, free candidate column may
copy its paired reference expression as its witness. Its recorded definition,
if any, takes precedence. A non-column or already-defined reply expression remains
a goal. This is “read equality” by witness construction, not a new restriction on
the source.

Because matching requests are also proved, deterministic memory can supply the
same answers in the paired run under the selected local interface contract.

== Ordered execution: a named contract, not a guessed theorem

The selected #code("legacy-ordered-execution-v1") contract describes a consecutive
local instruction window. The legacy execution encoder already uses this order.
It is not a consequence of arbitrary local AIR equations or generic global bus balance.

Before compiling the contract, the client checks the reference layout, arities,
receive/send roles, paired activity and known conflicting fields.
For an interior reference send followed by a receive it supplies

$ mu_s + mu_r = 0, $
$ mu_s ("pc"_s-"pc"_r)=0, quad mu_s(t_s-t_r)=0. $

These are generic source polynomials justified by the chosen contract.
The candidate's corresponding interior links are goals, as are its roles,
activity and boundary entry/exit fields.

All 1,129 formerly undecided execution-link constraints match these justified
reference links. The retained inventory includes 3,997 model-prerequisite checks.
Adding a stronger generic polynomial algorithm would not supply a missing
consecutiveness hypothesis; the semantic provider is the right layer.

#impl("src/redesign/execution_interface.py", "compile_execution_context; checked_execution_aliases")
#impl("src/redesign/interface.py", "_execution_goals")

== Memory matching and certified interior cancellation

If source and target have equal memory-interaction counts, the client proposes
positional pairs. If the counts differ, every row must be classified as kept,
proved inert, or part of a certified removed interior send/receive pair.
Unsupported leftovers prevent discharge.

A proposed pairing can be bad without being unsafe: all its field equalities
still have to be proved. Removal is different. Turning a source read-from equality
into a premise requires an independently justified certificate.

The selected memory model has deterministic chains with one input and one output
boundary per concrete cell. A receive consumes an earlier record's complete tuple.
The client separately names the receive-byte and recognized clock-web contracts,
including 29-bit seed timestamps.

The certificate construction checks multiplicities, source address normalizations,
integer clock gaps, receive thresholds and nonwrapping pointer representations.
An equality used to expose a source shape is itself checked by PolySolver.
The returned read facts are equations between the original source tuple expressions.

*Constant cells.* Sorted send times and proved receive cutoffs admit a conservative
unique-prefix criterion. When the cutoff counts force the entry receive and each
successive predecessor, the corresponding interior source is unique; the remaining
send is the output boundary. This is a sufficient criterion, not a complete
decision procedure for all memory graphs.

*Symbolic addresses.* The client covers possible aliases rather than selecting one
convenient address interpretation. For the supported two-base shape it covers
critical relative low residues and overapproximates compatible full-address
collisions, including no collision. Necessary congruences do not become assumed
pointer equalities.

For each feasible alias partition, the client builds an exact bipartite matching
problem including the input and output boundaries. An edge is forced only if
deleting it destroys every perfect matching. A proposed interior edge must be
forced throughout the covered feasible worlds.

*Soundness argument.* Every actual admissible memory execution induces one of the
covered alias worlds and one of the matchings allowed in that world.
An edge present in every matching of every such world is therefore present in the
actual execution. A receive consumes its predecessor tuple, so each certified
field equality follows from the source memory model.

Unknown active address spaces block partial certificates globally, because that
row might alias any known space. Unsupported facts in a *proved distinct* space
need not invalidate independent certificates elsewhere. A row is ignored as inert
only after its multiplicity is proved zero.

All 59 changed-memory plans certify 2,416 interior pairs, or 4,832 removed rows.
The symbolic #code("2100224:021->022") case certifies 141 pairs over 156 alias
partitions using 21,996 edge-deletion checks. This is graph and field reasoning,
not a call to a SAT or SMT solver.

#impl("src/redesign/memory_interface.py", "plan_memory")
#impl("src/redesign/memory_alias.py", "symbolic_space_plan; perfect_cell_matching")

== The asymmetry that protects soundness

The removal plan is computed from Before.

- *Completeness:* certified Before interior tuple equalities may be added as
  source consequences. They are facts about the reference run.
- *Soundness:* After is the reference. The reconstructed Before pair's tuple
  equalities and cancelling multiplicities are candidate goals under the witness.
  Before's facts are not copied into After's premise store.

An independently certified After read-from fact is legitimate in soundness
because it is derived from After's own reference semantics.
The source-read compiler also supplies useful kept-row read facts when no row
was removed; their validity does not depend on the optimizer having deleted them.

*Cancellation argument.* Equal payloads with opposite multiplicities contribute
zero to the field-valued net interface contribution. Kept pairs preserve the
remaining contribution. The result is correspondence *after* certified interior
elimination, rather than literal equality of the original active-message lists.
The M5 local replacement relation must account for that distinction.

Net field equality by itself does not prove full memory admissibility, nor recover
per-message multiplicities. Transport to a stronger specification needs the
appropriate multiplicity discipline and, where integer list counts are recovered
from field counts, the relevant length bound below $p$.

== Piecewise witnesses for shared internal columns <piecewise>

Shared names initially use identity, but identity is only one possible existential
witness. Some rule-based simplifications keep marker names while weakening their
internal representation. Their old values need not be the right candidate values.

The client first alpha-renames the relevant *candidate* columns. The reference
namespace stays unchanged. The new names can then receive flat definitions over
the reference namespace while satisfying D1 and D2.

Recorded #code("IfEqZero") recipes are interpreted in this client, not in
PolySolver. Supported tests reduce by checked equalities to an affine expression
in a source byte column with proved bounds. Splitting its interval below, at, and
above the canonical root yields disjoint exhaustive cases. Polynomial leaves and
supported constant-denominator quotients give flat definitions.

For leaf conditions $L_l$ and leaf witnesses $w_l$, the proof obligations are

$ H_R => or_l L_l, $
$ forall l, quad H_R and L_l =>
    "CandidateGoals"_C(w_l) and "IO"_M(x,w_l). $

*Soundness argument.* Every reference assignment belongs to a covered leaf.
Choose that leaf's witness. Its complete checked replay supplies all candidate
and interface goals. The disjoint interval partition gives one total piecewise
witness, without adding any leaf range as an unconditional source fact.

Every original constraint, stateless lookup, memory field, execution goal and
selector side check is replayed in every leaf. Even goals formerly proved under
identity are joined again under the new witness. Mixing verdicts from inconsistent
witnesses is forbidden, and the original obligation count is preserved.

The final certificates use eighteen leaves for #code("2104736") and six for
#code("2106368"), closing the thirty original soundness failures.
Their local gadget countermodels explain why identity was insufficient; those
countermodels are not claimed to be complete VM traces.

#impl("src/redesign/witness_view.py", "plan_shared_recipe_witness; check_witness_cover")
#impl("src/redesign/interface_witness.py", "finish_soundness_witness")

== Active rows and silent rows

An introduced global #code("is_valid") requires independent side checks:
Booleanity, satisfaction by the all-zero assignment, and zero traffic when inactive.
Only after those checks may the soundness source context be restricted to active
After rows.

The reverse simulation is then about active After executions. The inactive case
is accounted for by the declared silent-row convention. This does not claim that
every inactive raw After assignment reconstructs a satisfying active Before row.
The activity convention belongs in the stated application relation, not in a
silent assumption inside PolySolver.

#impl("src/redesign/validity.py", "active_selector")

= How the rules close the pass obligations <applications>

== The complete processing loop

For each adjacent dump pair, the implemented proof process is:

+ Choose the direction and its reference. Reserve reference-only abbreviations
  and declare the source namespace.
+ Add reference polynomials and justified source ranges. Compile selected
  execution, memory, table and architectural facts at the client boundary.
+ Propagate D/O/C and generic interval facts; prove proposed aliases and retry
  earlier proposals as the source context strengthens.
+ Build one flat candidate mapping, including permitted interface reads and
  reconstructed dropped variables.
+ Check every candidate polynomial. Check every stateless lookup using source
  congruence, the generic rules, or the selected table semantics.
+ Check M5 pairings, gated field equalities, removed-pair reconstruction,
  inert rows, execution links and selector side conditions.
+ If a shared-column recipe needs a piecewise witness, replay the *whole*
  candidate direction in every covered leaf and join those proofs.
+ Report the direction verified only when every required goal is discharged,
  every needed value is mapped, and every client/model prerequisite passes.

The final reported rule can be T or N even when an earlier D/C/U/root proof was
essential. For example, a bounded-root theorem can justify a source alias during
hint processing, after which hundreds of later goals become syntactic zero.
Final-rung counts are not a complete account of proof dependencies.

== Execution links and program rows

The #code("exec_bus") pass creates equalities linking successive clock expressions.
These were linear but absent from the bare source polynomial list.
The selected ordered execution model supplies exactly the relevant source
relations. Checked clock aliases then make the candidate constraints normalize.
This is a source-model issue solved in the redesign, not a reason to teach
PolySolver the meaning of an execution bus.

The #code("remove_disconnected") soundness cases require 1,190 removed
program-counter lookups. The client independently decodes the chosen ELF,
checks the complete tuple against the decoded instruction, and records the
artifact hash. #code("dump.block") is never accepted as the program.
Program membership is a client semantic check, not an inference about an
uninterpreted predicate by PolySolver.

A missing program artifact is not an algebraic puzzle. An SMT solver would also
need the intended program semantics before it could establish these table facts.

== Solver rewrites: flags, carries, and reference memory

Several recurring patterns account for the solver's former residuals.

*Finite flags, symbolic data.* D and C establish small flag domains and coupling.
F then checks identities for every permitted flag fit, leaving all data symbolic.
The final sweep records 64 direct finite-identity discharges in this pass family.

*Hidden output definitions.* A query about a computed output alone may expose no
finite parameters. The source-definition client isolates the output in an existing
source polynomial and submits its exact definition to #code("add_solved_all").
Once that equality is proved, ordinary F sees the flag-controlled expression.
This closes twenty-four high-byte output queries across eight instruction instances.

*Carry chains.* A checked carry definition may rewrite a Boolean carry into
$(a-b)/256$. Its old Boolean polynomial becomes a product of scaled affine
expressions. Byte ranges make one normalized factor nonzero; cancellation proves
$a=b$. A checked source-factor alias installs that equality, exposing the next limb.
Repeating this local reasoning closes eighteen formerly undecided higher-byte fields.
No unchecked “carry is zero” fact is asserted.

*Pointer and PC decompositions.* U proves equal decompositions from finite root
sets and narrow independent ranges. Bounded root cases prove the constant PC limbs
once source operand bytes are known. The rules compute candidate roots rather than
enumerating a wide limb range.

*Memory forwarding.* A source receive can inherit a value from a certified earlier
send even when the optimization keeps both interactions. The resulting reference
tuple equations make later arithmetic and M5 field comparisons normalize.

*Configured tuple ranges.* In #code("2104552:013->014"), four explicit tuple-table
rows with dimensions $(256,2048)$ constrain multiplication carries. For the first
carry relation, source bounds justify an integer equation

$ a-x+256c=0, quad a,x in [0,255], quad c in [0,2047]. $

Its whole lift lies strictly within $(-p,p)$, so it cannot hide a nonzero multiple
of $p$. Nonnegativity gives $256c=x-a<=255$, hence $c=0$ and $a=x$.
The later carry relations similarly determine the other lanes.
The client supplies tuple semantics; generic interval and equality reasoning
proves all twelve former field goals. This example passes without the RV32-zero flag.

The final exact replay of the intermediate solver inventory proves all 332 old
queries: 263 interface fields, 49 algebraic goals and twenty lookup-congruence goals.

== Rule-based rewrites: no-wrap, quotients, and a consistent witness

For an is-zero gadget, let $S=sum_i a_i$ with byte-ranged $a_i$.
A source equation $(1-c)S=0$ and the strict sum bound let S prove each
$(1-c)a_i=0$. A source relation involving a uniform inverse suggests values
for the dropped inverse markers. The witness helper proposes the terms; the
generic engine validates the substituted constraints.

If a recipe uses a total quotient, Q proves its nonzero and zero denominator cases.
Conditional lookup ranges become available only in the finite branches with a
proved active gate; CR closes the corresponding comparator and quotient goals.
U closes pointer lookup argument equalities.

The shared marker cases need the piecewise construction of @piecewise.
Their difficulty is not that a sufficiently strong equation solver would somehow
make identity the right witness. The redesign must choose an appropriate existential
witness. Every original goal is then rechecked under that same piecewise choice.

The final rule-based records include L, Q, S, N, CR, lookup-range proofs and joined
piecewise proofs. All 245 completeness and 245 soundness directions pass.

== Memory elimination: proving and reconstructing the interface

For completeness, a forced source interior write/read pair gives data and
timestamp equalities. This justifies substituting forwarded values and removes
the source of the former “bus-only columns” and “linear, no match” failures.
The kept rows are compared field by field under the constructed mapping.

For soundness, the same removed rows must be reconstructed from After's reference
facts. Candidate multiplicities must cancel and their mapped payloads must agree.
Free receive fields can be supplied as witnesses; nonfree replies and all computed
fields are proved. Candidate constraints and lookups are checked as well.

Thus the result is not obtained by skipping the memory half or by asserting the
candidate's removed-pair equalities. Every one of the 184 memory pass instances
passes in both directions under the selected M5 model.

== Every pass, rather than an aggregate step total

The table uses the frozen full-run profile described in @evidence.
Each entry is the number of fully discharged instances divided by the number of
instances of that pass. Both directions require all generated goal classes.

#let pass-order = (
  "exec_bus", "loop_iteration", "solver", "remove_trivial", "remove_free",
  "remove_disconnected", "simplify_exhaustive", "trivial_simp", "rule_based",
  "substitute_bus_interactio_fields", "memory", "low_degree_bus", "inlining",
  "range_constraints", "final",
)
#let count-for(pass, direction) = {
  let row = run.per_pass.find(r => r.at("pass") == pass and r.direction == direction)
  str(row.fully_discharged) + "/" + str(row.steps)
}
#table(
  columns: (1.65fr, 1fr, 1fr), inset: 5pt, stroke: 0.4pt + luma(78%),
  fill: (_, y) => if y == 0 { rgb("#e5edf6") } else { none },
  table.header([*Pass*], [*Completeness*], [*Soundness*]),
  ..pass-order.map(p => (
    code(p), count-for(p, "completeness"), count-for(p, "soundness")
  )).flatten(),
)

The observed discharge mechanisms include the following. Identity and triviality
still depend on correct mappings and source preparation; they do not bypass the
interface checks.

#block[
#set text(size: 9pt)
#table(
  columns: (1.5fr, 2.5fr), inset: 5pt, stroke: 0.4pt + luma(78%),
  table.header([*Pass*], [*Mechanisms in the recorded run*]),
  code("exec_bus"), [Ordered reference links; checked clock aliases; identical/zero candidate goals; M5 boundaries.],
  code("loop_iteration"), [Identity/zero goals after mapping; checked interface fields and environment compatibility.],
  code("solver"), [N/L/F, proved source aliases, source reads, bounds/roots/carry cancellation, lookup congruence and row checks.],
  code("remove_trivial"), [Identity/zero goals; zero-multiplicity classification and paired interface fields.],
  code("remove_free"), [Mapped dropped values, identity/zero equations and evaluated lookup rows.],
  code("remove_disconnected"), [Identity/zero equations, evaluated rows and independent program-table membership.],
  code("simplify_exhaustive"), [Identity/zero equations under the mapping and full interface checks.],
  code("trivial_simp"), [Identity/zero checks plus exact polynomial multiples M.],
  code("rule_based"), [L/Q/S/N/CR, range and uniqueness arguments, inverse witnesses and exhaustive shared-column witnesses.],
  code("substitute_bus_interactio_fields"), [Substituted tuple fields normalize under the mapping; model and field checks remain.],
  code("memory"), [Certified interior pairs, source read consequences, reconstructed witnesses and N/T field goals.],
  code("low_degree_bus"), [Range and symbolic table identities, N, constant row evaluation and M5 checks.],
  code("inlining"), [Composed definitions/substitutions, N, lookup congruence and evaluated rows.],
  code("range_constraints"), [Range and symbolic lookup identities, N and configured tuple-table checks.],
  code("final"), [N and lookup congruence after mapping; active/silent selector checks and interface fields.],
)
]

This table describes observed proof routes, not an exclusive allocation of each
rule to a pass. The generic engine has no pass-name dispatch.

= Evidence, assumptions, and reproduction <evidence>

== The exact selected profile

The full result enables:

- #code("--interface"): the documented M5 ordered execution and deterministic
  memory-chain contracts, together with named receive-byte and clock assumptions.
- An explicitly selected independently decoded ELF, pinned by its SHA-256.
  Decoding a chosen executable does not prove deployment binding.
- #code("--rv32-zero-register"): the standard RV32 invariant that AS1 cell zero
  contains zero. The helper first proves receive multiplicity $-1$, address space
  one, pointer zero, and four-byte arity before adding its zero-data consequences.

The old SMT encoder uses the corresponding zero-register read condition.
That does not make it a generic memory theorem. The new flag is explicit and is
not inferred from the ELF or enabled silently by the interface flag.

Without this architectural flag, the frozen solver-only sweep proves completeness
$148/184$ and soundness $184/184$. It leaves 596 exact completeness queries.
Changing only the flag proves all 596, covering 36 formerly failing directions.
Of those traces, 556 explicitly attribute the RV32 premise; forty lack complete
transitive alias attribution and are marked untraced.

This is evidence that the selected profile suffices. It is not a proof that each
individual query logically requires that extra premise, nor a proof of minimal
assumptions. An SMT solver cannot supply an absent architectural contract.

== What “fully discharged” establishes

In this report it means every generated candidate algebraic, stateless lookup,
M5 field/model and applicable selector obligation passes, with a complete mapping.
The run has zero errors, unmapped columns and undecided goals.
The guard records zero SMT calls and zero forbidden solver/subprocess attempts;
the proof-source hash is unchanged throughout the run.

The baseline table was a constraints/stateless run at #code("6acbc07").
The final mode additionally checks M5 paired interface goals under the explicitly
selected reference contracts. The comparison is therefore not a claim that the
stronger result came from the same bare polynomial premises alone.

All 14,625 originally undecided entries have a decision entry linked to their
verified complete candidate direction. Some have additional direct query replays;
the coverage ledger does not pretend that every entry stores a standalone proof term.

The result does not establish:

- That every globally legal VM execution satisfies the selected local
  admissibility and consecutive-window hypotheses.
- Agreement of the chosen explicit witness with powdr's actual witness generator.
- Binding to a deployed program, initial-memory image or enabled-chip configuration.
- A universal no-SMT procedure for future circuits or arbitrary polynomial systems.

In particular, the stronger specification's completeness theorem can be
witness-generator-directed. Existential local equivalence by itself does not prove
that separate agreement theorem. A global transport result also needs its precise
multiplicity and message-count hypotheses; raw field net equality is insufficient.

== Retained implementation evidence

The final guarded sweep took #run.meta.seconds seconds.
The recorded validation includes 621 passing tests, the JSON certificate-export
regression, and Ruff checks. An independent finite-field oracle checked 703 root
queries against 9,436 assignments and validated all 31 accepted certificates;
accepted source aliases were checked against 6,860 field models. A
#code("python -S") check exercised the generic paths with the standard library only.
These are implementation checks, not substitutes for the general arguments above.

The 621-test suite includes 23 tests of an isolated diagnostic exporter in
#code("test_validate_residuals.py"); several invoke an installed Z3 binary.
Those optional diagnostic tests are separate from the guarded corpus proof run.
They supply no premises or verdicts to its pass counts. The remaining 598 tests
can be selected without that diagnostic file. The zero-SMT claim concerns the
guarded discharge path, not an assertion that no validation tool anywhere in the
repository can invoke SMT.

Files relative to this checkout:

- #code("experiments/no_smt/RESULTS.json"): per-pass metadata and evidence hashes.
- #code("experiments/no_smt/CASE_DECISIONS.jsonl"): every original undecided case.
- #code("reports/frontier-final.json"): the complete frozen sweep.
- #code("reports/frontier-final.steps.jsonl"): its completed-direction journal.
- #code("reports/frontier-final.witnesses.json"): exhaustive piecewise certificates.
- #code("reports/frontier-solver-final-ledger.json"): all 332 intermediate solver queries.
- #code("reports/frontier-profile-boundary.json"): the 596-query profile comparison.
- #code("reports/frontier-exec.json"): execution links and program-row decisions.
- #code("reports/memory-interface-plans-final.json"): the changed-memory certificates.
- #code("experiments/no_smt/independent_final_review.txt"): the independent rule review.

Large reports are retained locally and ignored by Git. The result summary,
case-decision ledger, source, and this write-up are versioned on the throwaway
branch. The original working checkout was not edited.

*Proof-source SHA-256* \
#code(run.meta.source_sha256)

*Corpus SHA-256* \
#code(run.meta.inputs_sha256)

*Selected ELF SHA-256* \
#code(run.meta.program_sha256)

== Reproduction

From the throwaway checkout, using the existing environment, the backend-free
core/client test selection and guarded proof sweep are:

#raw(
  "../verifier/.venv/bin/python -m pytest \\\n"
  + "  tests/polysolver tests/redesign \\\n"
  + "  --ignore=tests/redesign/test_validate_residuals.py -q\n\n"
  + "../verifier/.venv/bin/python \\\n"
  + "  experiments/no_smt/frontier_benchmark.py \\\n"
  + "  --output reports/recheck-frontier.json \\\n"
  + "  --rv32-zero-register \\\n"
  + "  --program-elf <path-to-the-selected-guest-ELF> \\\n"
  + "  --program-sha256 \\\n"
  + "  6e71a26695939ff9634cced16010086ade7fa437f7c860ca83d1edf7f68c5290",
  block: true, lang: "sh")

The benchmark selects the M5 interface mode. For the profile comparison omit
#code("--rv32-zero-register") and add #code("--passes solver").
To run the full 621-test validation suite, omit the test command's ignore option;
that also enables the isolated diagnostic exporter tests described above.
For a single pair, the redesign CLI supports #code("--interface"),
#code("--rv32-zero-register"), the program options and #code("--json").
No environment reinstall is required.

The Typst source reads the adjacent versioned #code("RESULTS.json") for its table
and fingerprints. Compile this document with:

#raw(
  "typst compile experiments/no_smt/polysolver-discharge.typ \\\n"
  + "  experiments/no_smt/polysolver-discharge.pdf",
  block: true, lang: "sh")

= Source map and rule index <sources>

The executable implementation at #code("1d9249f"), rather than older introductory
comments, is the authority for which rule paths are present in this experiment.
For example, some early comments mention only N/S checked equations and omit the
later finite, cancellation, interval and root rules.

#block[
#set text(size: 9pt)
#table(
  columns: (1.25fr, 2.75fr), inset: 5pt, stroke: 0.4pt + luma(78%),
  table.header([*Inference / mechanism*], [*Implementation*]),
  [T/N; Dom/Sol; D/O/C; checked aliases], [#code("src/polysolver/solver.py")],
  [Sparse expansion and zero keys], [#code("src/polysolver/poly.py")],
  [L], [#code("src/polysolver/linear.py")],
  [M and checked products], [#code("src/polysolver/divisibility.py")],
  [C's universal-value search], [#code("src/polysolver/enumeration.py")],
  [B and expression/Boolean intervals], [#code("src/polysolver/bounds.py")],
  [S], [#code("src/polysolver/solver.py") · #code("_rule_s; _no_wrap")],
  [Nonzero cancellation], [#code("src/polysolver/nonzero_factor.py")],
  [F], [#code("src/polysolver/finite_query.py")],
  [U, including hierarchical U], [#code("src/polysolver/uniqueness.py")],
  [Bounded root cases], [#code("src/polysolver/root_cases.py")],
  [CR], [#code("src/polysolver/conditional.py")],
  [D1–D3 and typed quotient definitions], [#code("src/polysolver/defs.py") · #code("solver.make_defs")],
  [Q and bounded zero-sum splitting], [#code("src/polysolver/quotient.py")],
  [Generic witness proposals], [#code("src/polysolver/witness.py")],
  [Direction, context, full goal coverage], [#code("src/redesign/check.py; interface.py; sweep.py")],
  [Table facts and lookup transfer], [#code("src/redesign/adapter.py; lookup_rows.py")],
  [Memory certificates and source reads], [#code("src/redesign/memory_interface.py") \ #code("memory_alias.py; reference_reads.py")],
  [Piecewise witness construction/join], [#code("src/redesign/witness_view.py") \ #code("interface_witness.py")],
)
]

The principal design sources were read in place:

- #code("arie-btf/verifier-redesign/verifier-redesign.typ"), especially the
  PolySolver contract, mapping rules, and Step C/M5.
- #code("powdr-btf/durable/redesign-scope-mapping-polysolver.md"), for the
  circuit-independent layer and source/candidate polarity.
- #code("powdr-btf/durable/polysolver-rules-d-o-c-soundness-argument.md"), for the
  inductive Dom/Sol argument and scheduling independence.
- #code("arie-btf/durable/what-equivalence-can-transport-to-the-spec.md"), for the
  separate global transport and witness-generator obligations.

The older notes deliberately describe earlier milestones. This experiment extends
their generic proof layer and implements the M5 client while retaining their
separation of responsibilities.
