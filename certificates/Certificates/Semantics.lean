/-
What a certificate means. This file is the checker's trust base: the main theorem,
`check_sound` in Soundness.lean, says that a certificate the checker accepts means what
`Cert.Sound`, at the end of this file, says. The checker's own computations are elsewhere
and proved against this file; it uses from here only the leaves each entry rests on.

A certificate is the JSON file that `PolySolver.certificate()` writes; Parse.lean reads it
into the structures below. The names follow LOGICAL-FORMULATION.md, part A1.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Dedup
import Lean.Data.Json.Basic
import Std.Data.HashMap

namespace Certificates

/-! ## Polynomials -/

/-- A monomial: a product of variables, each raised to an exponent, written as a list of
(variable, exponent) pairs. A variable is a number, its index in the certificate's list of
variables. A variable may appear more than once, and the empty list is 1. -/
abbrev Mono := List (Nat × Nat)

/-- A polynomial: a sum of terms, each a coefficient times a monomial. The same monomial
may appear in more than one term, and the empty list is 0. -/
abbrev Poly := List (Int × Mono)

/-- An expression as the caller wrote it: numbers and variables, joined by −, + and ·. -/
inductive Expr where
  | num (c : Int)
  | var (x : Nat)
  | neg (a : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)

/-- A polynomial of a fact: expanded, or as the caller wrote it. -/
inductive Term where
  | poly (e : Poly)
  | written (e : Expr)

section Values

variable {p : Nat}

/-- A monomial's value, where each variable x has the value `v x`. -/
def Mono.eval (v : Nat → ZMod p) (m : Mono) : ZMod p :=
  (m.map fun (x, k) => v x ^ k).prod

/-- A polynomial's value: the sum of its terms' values. -/
def Poly.eval (v : Nat → ZMod p) (e : Poly) : ZMod p :=
  (e.map fun (c, m) => (c : ZMod p) * Mono.eval v m).sum

/-- An expression's value. -/
def Expr.eval (v : Nat → ZMod p) : Expr → ZMod p
  | .num c => c
  | .var x => v x
  | .neg a => -a.eval v
  | .add a b => a.eval v + b.eval v
  | .sub a b => a.eval v - b.eval v
  | .mul a b => a.eval v * b.eval v

/-- A term's value. -/
def Term.eval (v : Nat → ZMod p) : Term → ZMod p
  | .poly e => Poly.eval v e
  | .written e => e.eval v

/-- ⟦e⟧: the integer in [0, p) that stands for e's value. -/
def Term.rep (v : Nat → ZMod p) (t : Term) : Int := (t.eval v).val

end Values

/-! ## The integer value N(e) -/

/-- The signed value of c: the integer in (−p/2, p/2) congruent to c, for an odd p. -/
def signed (p : Nat) (c : Int) : Int :=
  let r := c % p
  if 2 * r < p then r else r - p

/-- The degree of a monomial: the sum of its exponents. -/
def Mono.degree (m : Mono) : Nat := (m.map (·.2)).sum

/-- The exponent of x in a monomial: the sum of the exponents it gives x. -/
def Mono.deg (m : Mono) (x : Nat) : Nat := (m.map fun (y, k) => if y = x then k else 0).sum

/-- The variables of e, each once. -/
def Poly.vars (e : Poly) : List Nat := (e.flatMap fun (_, m) => m.map (·.1)).dedup

/-- e's constant coefficient: the sum of the coefficients of e's terms of degree 0. -/
def Poly.constCoeff (e : Poly) : Int :=
  ((e.filter fun (_, m) => m.degree == 0).map (·.1)).sum

/-- e's coefficient of x: the sum of the coefficients of e's terms whose monomial is x. -/
def Poly.coeffOf (e : Poly) (x : Nat) : Int :=
  ((e.filter fun (_, m) => m.degree == 1 && m.deg x == 1).map (·.1)).sum

/-- N(e), the integer value of e: the signed value of its constant coefficient, plus, for
each variable x, the signed value of x's coefficient times ⟦x⟧, not reduced mod p.
A coefficient sums every term with its monomial, so N(e) does not depend on how e is
written. N reads only the terms of degree 0 and 1: it is A1's N(e) for an affine e, and a
rule that derives an integer range checks that its polynomial is affine. -/
def Poly.intVal {p : Nat} (v : Nat → ZMod p) (e : Poly) : Int :=
  signed p e.constCoeff + (e.vars.map fun x => signed p (e.coeffOf x) * (v x).val).sum

/-! ## Facts -/

/-- The right-hand side of a Case: a term, or a Case (c = 0 ? a : b) itself. -/
inductive Branch where
  | term (t : Term)
  | case (c : Term) (a b : Branch)

/-- The facts of A1, one per kind of the JSON format. -/
inductive Fact where
  /-- e = 0 -/
  | eq0 (e : Term)
  /-- e ≠ 0 -/
  | ne0 (e : Term)
  /-- lo ≤ ⟦e⟧ ≤ hi: a range -/
  | range (e : Term) (lo hi : Int)
  /-- ⟦e⟧ ∈ values: a finite set -/
  | set (e : Term) (values : List Int)
  /-- L ≤ N(e) ≤ H: an integer range -/
  | irange (e : Poly) (L H : Int)
  /-- onehot(x₁, …, xₙ) -/
  | onehot (xs : List Nat)
  /-- g ≠ 0 ⇒ lo ≤ ⟦e⟧ ≤ hi: a gated range -/
  | gated (g e : Term) (lo hi : Int)
  /-- AnyOf(G₁, …, Gₖ), each Gᵢ a list of facts -/
  | anyof (options : List (List Fact))
  /-- ⊥ -/
  | bottom
  /-- f ≔ (c = 0 ? a : b): a Case -/
  | case (f : Nat) (c : Term) (a b : Branch)

section Holds

variable {p : Nat} (v : Nat → ZMod p)

/-- A branch's value: the branch that its condition picks. -/
def Branch.eval : Branch → ZMod p
  | .term t => t.eval v
  | .case c a b => if c.eval v = 0 then a.eval else b.eval

mutual
/-- When a fact holds, where each variable x has the value `v x` (A1's table). -/
def Fact.Holds : Fact → Prop
  | .eq0 e => e.eval v = 0
  | .ne0 e => e.eval v ≠ 0
  | .range e lo hi => lo ≤ e.rep v ∧ e.rep v ≤ hi
  | .set e values => e.rep v ∈ values
  | .irange e L H => L ≤ e.intVal v ∧ e.intVal v ≤ H
  | .onehot xs => ∃ i < xs.length, ∀ (j : Nat) (h : j < xs.length),
      v xs[j] = if j = i then 1 else 0
  | .gated g e lo hi => g.eval v ≠ 0 → lo ≤ e.rep v ∧ e.rep v ≤ hi
  | .anyof options => AnyHolds options
  | .bottom => False
  | .case f c a b => v f = (Branch.case c a b).eval v

/-- Every fact of the list holds. -/
def AllHold : List Fact → Prop
  | [] => True
  | φ :: φs => φ.Holds ∧ AllHold φs

/-- Every fact of some list among the options holds. -/
def AnyHolds : List (List Fact) → Prop
  | [] => False
  | G :: Gs => AllHold G ∨ AnyHolds Gs
end

end Holds

/-! ## Certificates -/

/-- One entry: rule `rule` concludes `fact` from the entries `premises`. -/
structure Entry where
  id : Nat
  rule : String
  premises : List Nat
  fact : Fact
  /-- Data "discharges", of a Split, Cases or Define: for each of its last premises, the
  leaves that premise assumed. The checker rejects any other rule's entry that has some. -/
  discharges : List (List Nat)
  /-- The rest of the entry's data, read by the rule's check. -/
  data : Lean.Json

/-- An answer: its name, whether its verdict is "implied", and its proof entry. -/
structure Answer where
  name : String
  implied : Bool
  proof : Option Nat

/-- A certificate. -/
structure Cert where
  /-- The prime. -/
  p : Nat
  /-- The variables' names: variable i is `names[i]`. These are "variables", then any other
  name that a written expression uses. -/
  names : Array String
  /-- The internal names, each given by a Name leaf. -/
  fresh : List Nat
  /-- (i, d): variable i is the inverse of the polynomial d. -/
  inverses : List (Nat × Poly)
  entries : List Entry
  answers : List Answer

/-- The value of each variable in a model M, which gives every variable a value: M's own,
or, for a variable listed in "inverses" with polynomial d, the inverse of d's value in M
(with 0⁻¹ = 0). -/
def Cert.value (c : Cert) (M : Nat → ZMod c.p) (x : Nat) : ZMod c.p :=
  match c.inverses.lookup x with
  | some d => (Poly.eval M d)⁻¹
  | none => M x

/-- The entry with id i. -/
def Cert.entry? (c : Cert) (i : Nat) : Option Entry := c.entries.find? (·.id == i)

/-- The kinds of leaf: entries that no rule concludes. -/
def isLeaf (rule : String) : Bool := rule ∈ ["Input", "Def", "Name", "Assume", "Hole"]

/-- The union of two lists of ids, by merging them: of two lists sorted from the largest
id down, it is sorted so too, with each id once. Every id of either list is in it, and no
other. -/
def union : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if y < x then x :: union xs (y :: ys)
    else if x < y then y :: union (x :: xs) ys
    else x :: union xs ys

/-- The leaves an entry rests on, given those of the entries before it (`below`). A leaf
rests on itself. Any other entry rests on its premises' leaves, except that each of its
last premises that has a list in "discharges" loses the leaves of that list. -/
def Entry.restsOn (below : Nat → List Nat) (e : Entry) : List Nat :=
  if isLeaf e.rule then [e.id] else
  let k := e.premises.length - e.discharges.length
  let kept := (e.premises.take k).map below
  let assumed := ((e.premises.drop k).zip e.discharges).map fun (q, gone) =>
    (below q).filter (· ∉ gone)
  (kept ++ assumed).foldr union []

/-- The leaves each entry rests on, by id, found entry by entry in order. -/
def Cert.leaves (c : Cert) : Std.HashMap Nat (List Nat) :=
  c.entries.foldl (fun m e => m.insert e.id (e.restsOn fun q => m[q]?.getD [])) {}

/-- What a certificate says: p is a prime above 2, and for each answer whose verdict is
implied, its proof is an entry i that rests only on Input and Def leaves, and every model
in which the facts of those leaves hold is a model of i's fact. -/
def Cert.Sound (c : Cert) : Prop :=
  c.p.Prime ∧ 2 < c.p ∧
  ∀ a ∈ c.answers, a.implied →
    ∃ i e, a.proof = some i ∧ c.entry? i = some e ∧
      let leaves := c.leaves[i]?.getD []
      (∀ l ∈ leaves, ∃ leaf, c.entry? l = some leaf ∧ (leaf.rule = "Input" ∨ leaf.rule = "Def")) ∧
      ∀ M : Nat → ZMod c.p,
        (∀ l ∈ leaves, ∀ leaf, c.entry? l = some leaf → leaf.fact.Holds (c.value M)) →
        e.fact.Holds (c.value M)

end Certificates
