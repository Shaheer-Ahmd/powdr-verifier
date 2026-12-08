/-
Lemmas that the rules' checks share: the prime, ⟦e⟧, terms compared and read as constants
or variables, lists of facts, facts compared, the variables of a fact and why a fact
depends only on their values, lawful valuations, polynomials at constant values, N(e) of
an affine e, and onehot sums.
-/
import Certificates.Rule
import Certificates.Facts
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Group.Unbundled.Int

-- The linter does not see that a mutual block's theorems use a variable through each other.
set_option linter.unusedSectionVars false

namespace Certificates

/-! ## The prime

A rule's soundness gets `hwf : c.Wf`. `haveI := hwf.fact` makes `ZMod c.p` a field (the
instance is in Mathlib.Algebra.Field.ZMod, imported here), and `haveI := hwf.neZero` gives
the lemmas about `ZMod.val` that need p ≠ 0. -/

theorem Cert.Wf.prime {c : Cert} (h : c.Wf) : c.p.Prime := h.1

theorem Cert.Wf.two_lt {c : Cert} (h : c.Wf) : 2 < c.p := h.2.1

theorem Cert.Wf.fact {c : Cert} (h : c.Wf) : _root_.Fact c.p.Prime := ⟨h.1⟩

theorem Cert.Wf.neZero {c : Cert} (h : c.Wf) : NeZero c.p := ⟨by have := h.2.1; omega⟩

theorem Cert.Wf.one_lt {c : Cert} (h : c.Wf) : _root_.Fact (1 < c.p) := ⟨by have := h.2.1; omega⟩

/-- p is odd. -/
theorem Cert.Wf.odd {c : Cert} (h : c.Wf) : c.p % 2 = 1 :=
  Nat.odd_iff.mp (h.1.odd_of_ne_two (by have := h.2.1; omega))

/-! ## ⟦e⟧ -/

section Rep

variable {p : Nat} (v : Nat → ZMod p)

theorem Term.rep_nonneg (t : Term) : 0 ≤ t.rep v := by
  unfold Term.rep; omega

theorem Term.rep_lt [NeZero p] (t : Term) : t.rep v < p := by
  unfold Term.rep; exact_mod_cast ZMod.val_lt _

/-- ⟦e⟧ stands for e's value. -/
theorem Term.cast_rep [NeZero p] (t : Term) : ((t.rep v : Int) : ZMod p) = t.eval v := by
  simp [Term.rep]

/-- ⟦e⟧ = k mod p, where e's value is k. -/
theorem Term.rep_of_eval [NeZero p] {t : Term} {k : Int} (h : t.eval v = k) :
    t.rep v = k % p := by
  rw [Term.rep, h, ZMod.val_intCast]

/-- For k in [0, p), ⟦e⟧ = k exactly when e's value is k. -/
theorem Term.rep_eq_iff [NeZero p] {t : Term} {k : Int} (h0 : 0 ≤ k) (hk : k < p) :
    t.rep v = k ↔ t.eval v = k := by
  constructor
  · intro h; rw [← Term.cast_rep, h]
  · intro h; rw [Term.rep_of_eval v h, Int.emod_eq_of_lt h0 hk]

theorem Term.rep_eq_zero_iff {t : Term} : t.rep v = 0 ↔ t.eval v = 0 := by
  simp [Term.rep, ZMod.val_eq_zero]

/-- Two terms of the same value have the same ⟦e⟧. -/
theorem Term.rep_of_eval_eq {a b : Term} (h : a.eval v = b.eval v) : a.rep v = b.rep v := by
  simp [Term.rep, h]

end Rep

/-! ## Terms compared, and read as a constant or a variable -/

/-- a ≡ b, for two terms. -/
def Term.equiv (p : Nat) (a b : Term) : Bool := Poly.equiv p (a.toPoly p) (b.toPoly p)

/-- e ≡ k for an integer k in [0, p): k when e's normal form is a constant or empty. -/
def Poly.asConst? (p : Nat) (e : Poly) : Option Int :=
  match Poly.norm p e with
  | [] => some 0
  | [(k, [])] => some k
  | _ => none

/-- e ≡ x for a variable x: x when e's normal form is 1·x. -/
def Poly.asVar? (p : Nat) (e : Poly) : Option Nat :=
  match Poly.norm p e with
  | [(c, [(x, k)])] => if c = 1 ∧ k = 1 then some x else none
  | _ => none

def Term.asConst? (p : Nat) (t : Term) : Option Int := Poly.asConst? p (t.toPoly p)

def Term.asVar? (p : Nat) (t : Term) : Option Nat := Poly.asVar? p (t.toPoly p)

section Read

variable {p : Nat} (v : Nat → ZMod p)

theorem Term.equiv_eval {a b : Term} (h : Term.equiv p a b = true) : a.eval v = b.eval v := by
  have := Poly.equiv_sound v h
  rwa [Term.eval_toPoly, Term.eval_toPoly] at this

theorem Term.equiv_rep {a b : Term} (h : Term.equiv p a b = true) : a.rep v = b.rep v :=
  Term.rep_of_eval_eq v (Term.equiv_eval v h)

theorem Poly.eval_of_asConst? {e : Poly} {k : Int} (h : Poly.asConst? p e = some k) :
    Poly.eval v e = k := by
  rw [← Poly.eval_norm (p := p)]
  unfold Poly.asConst? at h
  split at h
  · rename_i hn; cases h; simp [hn]
  · rename_i k' hn; cases h; simp [hn]
  · cases h

theorem Poly.eval_of_asVar? {e : Poly} {x : Nat} (h : Poly.asVar? p e = some x) :
    Poly.eval v e = v x := by
  rw [← Poly.eval_norm (p := p)]
  unfold Poly.asVar? at h
  split at h
  · rename_i c y k hn
    split at h
    · rename_i hck
      obtain ⟨rfl, rfl⟩ := hck
      cases h
      simp [hn]
    · cases h
  · cases h

theorem Term.eval_of_asConst? {t : Term} {k : Int} (h : Term.asConst? p t = some k) :
    t.eval v = k := by
  rw [← Term.eval_toPoly (p := p)]; exact Poly.eval_of_asConst? v h

theorem Term.eval_of_asVar? {t : Term} {x : Nat} (h : Term.asVar? p t = some x) :
    t.eval v = v x := by
  rw [← Term.eval_toPoly (p := p)]; exact Poly.eval_of_asVar? v h

end Read

/-! ## Lists of facts -/

section Lists

variable {p : Nat} (v : Nat → ZMod p)

theorem allHold_iff : ∀ {φs : List Fact}, AllHold v φs ↔ ∀ φ ∈ φs, φ.Holds v
  | [] => by simp [AllHold]
  | φ :: φs => by simp [AllHold, allHold_iff (φs := φs)]

theorem anyHolds_iff : ∀ {os : List (List Fact)}, AnyHolds v os ↔ ∃ G ∈ os, AllHold v G
  | [] => by simp [AnyHolds]
  | G :: Gs => by simp [AnyHolds, anyHolds_iff (os := Gs)]

theorem allHold_append {φs ψs : List Fact} :
    AllHold v (φs ++ ψs) ↔ AllHold v φs ∧ AllHold v ψs := by
  simp only [allHold_iff, List.mem_append]
  constructor
  · intro h; exact ⟨fun φ hφ => h φ (.inl hφ), fun φ hφ => h φ (.inr hφ)⟩
  · rintro ⟨h1, h2⟩ φ (hφ | hφ)
    · exact h1 φ hφ
    · exact h2 φ hφ

end Lists

/-! ## Facts compared as written -/

deriving instance DecidableEq for Expr
deriving instance DecidableEq for Term
deriving instance DecidableEq for Branch

mutual
/-- φ and ψ are the same fact, as written. -/
def Fact.beq : Fact → Fact → Bool
  | .eq0 a, .eq0 b => decide (a = b)
  | .ne0 a, .ne0 b => decide (a = b)
  | .range a lo hi, .range b lo' hi' => decide (a = b ∧ lo = lo' ∧ hi = hi')
  | .set a D, .set b D' => decide (a = b ∧ D = D')
  | .irange a L H, .irange b L' H' => decide (a = b ∧ L = L' ∧ H = H')
  | .onehot xs, .onehot ys => decide (xs = ys)
  | .gated g a lo hi, .gated g' b lo' hi' => decide (g = g' ∧ a = b ∧ lo = lo' ∧ hi = hi')
  | .anyof os, .anyof os' => Fact.beqOptions os os'
  | .bottom, .bottom => true
  | .case f c a b, .case f' c' a' b' => decide (f = f' ∧ c = c' ∧ a = a' ∧ b = b')
  | _, _ => false

def Fact.beqAll : List Fact → List Fact → Bool
  | [], [] => true
  | φ :: φs, ψ :: ψs => Fact.beq φ ψ && Fact.beqAll φs ψs
  | _, _ => false

def Fact.beqOptions : List (List Fact) → List (List Fact) → Bool
  | [], [] => true
  | G :: Gs, H :: Hs => Fact.beqAll G H && Fact.beqOptions Gs Hs
  | _, _ => false
end

mutual
theorem Fact.eq_of_beq : ∀ {φ ψ : Fact}, Fact.beq φ ψ = true → φ = ψ
  | .eq0 _, .eq0 _, h | .ne0 _, .ne0 _, h => by simp_all [Fact.beq]
  | .range .., .range .., h | .set .., .set .., h | .irange .., .irange .., h => by
    simp_all [Fact.beq]
  | .onehot _, .onehot _, h | .gated .., .gated .., h | .case .., .case .., h => by
    simp_all [Fact.beq]
  | .bottom, .bottom, _ => rfl
  | .anyof _, .anyof _, h => by
    simp only [Fact.beq] at h; rw [Fact.eq_of_beqOptions h]
  | .eq0 _, .ne0 _, h | .eq0 _, .range .., h | .eq0 _, .set .., h | .eq0 _, .irange .., h
  | .eq0 _, .onehot _, h | .eq0 _, .gated .., h | .eq0 _, .anyof _, h | .eq0 _, .bottom, h
  | .eq0 _, .case .., h => by simp [Fact.beq] at h
  | .ne0 _, .eq0 _, h | .ne0 _, .range .., h | .ne0 _, .set .., h | .ne0 _, .irange .., h
  | .ne0 _, .onehot _, h | .ne0 _, .gated .., h | .ne0 _, .anyof _, h | .ne0 _, .bottom, h
  | .ne0 _, .case .., h => by simp [Fact.beq] at h
  | .range .., .eq0 _, h | .range .., .ne0 _, h | .range .., .set .., h
  | .range .., .irange .., h | .range .., .onehot _, h | .range .., .gated .., h
  | .range .., .anyof _, h | .range .., .bottom, h | .range .., .case .., h => by
    simp [Fact.beq] at h
  | .set .., .eq0 _, h | .set .., .ne0 _, h | .set .., .range .., h
  | .set .., .irange .., h | .set .., .onehot _, h | .set .., .gated .., h
  | .set .., .anyof _, h | .set .., .bottom, h | .set .., .case .., h => by
    simp [Fact.beq] at h
  | .irange .., .eq0 _, h | .irange .., .ne0 _, h | .irange .., .range .., h
  | .irange .., .set .., h | .irange .., .onehot _, h | .irange .., .gated .., h
  | .irange .., .anyof _, h | .irange .., .bottom, h | .irange .., .case .., h => by
    simp [Fact.beq] at h
  | .onehot _, .eq0 _, h | .onehot _, .ne0 _, h | .onehot _, .range .., h
  | .onehot _, .set .., h | .onehot _, .irange .., h | .onehot _, .gated .., h
  | .onehot _, .anyof _, h | .onehot _, .bottom, h | .onehot _, .case .., h => by
    simp [Fact.beq] at h
  | .gated .., .eq0 _, h | .gated .., .ne0 _, h | .gated .., .range .., h
  | .gated .., .set .., h | .gated .., .irange .., h | .gated .., .onehot _, h
  | .gated .., .anyof _, h | .gated .., .bottom, h | .gated .., .case .., h => by
    simp [Fact.beq] at h
  | .anyof _, .eq0 _, h | .anyof _, .ne0 _, h | .anyof _, .range .., h
  | .anyof _, .set .., h | .anyof _, .irange .., h | .anyof _, .onehot _, h
  | .anyof _, .gated .., h | .anyof _, .bottom, h | .anyof _, .case .., h => by
    simp [Fact.beq] at h
  | .bottom, .eq0 _, h | .bottom, .ne0 _, h | .bottom, .range .., h
  | .bottom, .set .., h | .bottom, .irange .., h | .bottom, .onehot _, h
  | .bottom, .gated .., h | .bottom, .anyof _, h | .bottom, .case .., h => by
    simp [Fact.beq] at h
  | .case .., .eq0 _, h | .case .., .ne0 _, h | .case .., .range .., h
  | .case .., .set .., h | .case .., .irange .., h | .case .., .onehot _, h
  | .case .., .gated .., h | .case .., .anyof _, h | .case .., .bottom, h => by
    simp [Fact.beq] at h

theorem Fact.eq_of_beqAll : ∀ {G H : List Fact}, Fact.beqAll G H = true → G = H
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Fact.beqAll, Bool.and_eq_true] at h
    rw [Fact.eq_of_beq h.1, Fact.eq_of_beqAll h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Fact.beqAll] at h

theorem Fact.eq_of_beqOptions : ∀ {os os' : List (List Fact)},
    Fact.beqOptions os os' = true → os = os'
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Fact.beqOptions, Bool.and_eq_true] at h
    rw [Fact.eq_of_beqAll h.1, Fact.eq_of_beqOptions h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Fact.beqOptions] at h
end

/-! ## The variables of a fact

A fact's truth depends only on the values of its variables (`Fact.holds_congr`), so a
valuation changed at a variable the fact does not mention keeps it true or false. -/

/-- The variables of an expression, with repeats. -/
def Expr.vars : Expr → List Nat
  | .num _ => []
  | .var x => [x]
  | .neg a => a.vars
  | .add a b | .sub a b | .mul a b => a.vars ++ b.vars

/-- The variables of a term. -/
def Term.vars : Term → List Nat
  | .poly e => Poly.vars e
  | .written e => e.vars

/-- The variables of a branch. -/
def Branch.vars : Branch → List Nat
  | .term t => t.vars
  | .case c a b => c.vars ++ a.vars ++ b.vars

mutual
/-- The variables of a fact, with repeats: those of its polynomials, the members of a
onehot fact, and the variable a Case defines. -/
def Fact.vars : Fact → List Nat
  | .eq0 e | .ne0 e | .range e _ _ | .set e _ => e.vars
  | .irange e _ _ => Poly.vars e
  | .onehot xs => xs
  | .gated g e _ _ => g.vars ++ e.vars
  | .anyof os => Fact.varsOptions os
  | .bottom => []
  | .case f c a b => f :: (c.vars ++ a.vars ++ b.vars)

def Fact.varsAll : List Fact → List Nat
  | [] => []
  | φ :: φs => φ.vars ++ Fact.varsAll φs

def Fact.varsOptions : List (List Fact) → List Nat
  | [] => []
  | G :: Gs => Fact.varsAll G ++ Fact.varsOptions Gs
end

section Frame

variable {p : Nat} {v w : Nat → ZMod p}

theorem Mono.eval_congr :
    ∀ {m : Mono}, (∀ x ∈ m.map (·.1), v x = w x) → Mono.eval v m = Mono.eval w m
  | [], _ => rfl
  | (x, k) :: m, h => by
    simp only [List.map_cons, List.mem_cons] at h
    rw [Mono.eval_cons, Mono.eval_cons, h x (.inl rfl), Mono.eval_congr fun y hy => h y (.inr hy)]

theorem Poly.eval_congr {e : Poly} (h : ∀ x ∈ Poly.vars e, v x = w x) :
    Poly.eval v e = Poly.eval w e := by
  simp only [Poly.vars, List.mem_dedup, List.mem_flatMap] at h
  induction e with
  | nil => rfl
  | cons cm e ih =>
    obtain ⟨c, m⟩ := cm
    rw [Poly.eval_cons, Poly.eval_cons,
      Mono.eval_congr fun x hx => h x ⟨(c, m), List.mem_cons_self .., hx⟩,
      ih fun x ⟨t, ht, hx⟩ => h x ⟨t, List.mem_cons_of_mem _ ht, hx⟩]

theorem Expr.eval_congr : ∀ {e : Expr}, (∀ x ∈ e.vars, v x = w x) → e.eval v = e.eval w
  | .num _, _ => rfl
  | .var x, h => h x (by simp [Expr.vars])
  | .neg a, h => by simp only [Expr.eval, Expr.eval_congr (e := a) h]
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [Expr.vars, List.mem_append] at h
    simp only [Expr.eval, Expr.eval_congr (e := a) fun x hx => h x (.inl hx),
      Expr.eval_congr (e := b) fun x hx => h x (.inr hx)]

theorem Term.eval_congr {t : Term} (h : ∀ x ∈ t.vars, v x = w x) : t.eval v = t.eval w := by
  cases t with
  | poly e => exact Poly.eval_congr h
  | written e => exact Expr.eval_congr h

theorem Term.rep_congr {t : Term} (h : ∀ x ∈ t.vars, v x = w x) : t.rep v = t.rep w := by
  simp [Term.rep, Term.eval_congr h]

theorem Branch.eval_congr : ∀ {b : Branch}, (∀ x ∈ b.vars, v x = w x) → b.eval v = b.eval w
  | .term t, h => Term.eval_congr h
  | .case c a b, h => by
    simp only [Branch.vars, List.mem_append] at h
    simp only [Branch.eval, Term.eval_congr (t := c) fun x hx => h x (.inl (.inl hx)),
      Branch.eval_congr (b := a) fun x hx => h x (.inl (.inr hx)),
      Branch.eval_congr (b := b) fun x hx => h x (.inr hx)]

theorem Poly.intVal_congr {e : Poly} (h : ∀ x ∈ Poly.vars e, v x = w x) :
    e.intVal v = e.intVal w := by
  unfold Poly.intVal
  congr 1
  congr 1
  exact List.map_congr_left fun x hx => by rw [h x hx]

mutual
theorem Fact.holds_of_congr :
    ∀ {φ : Fact}, (∀ x ∈ φ.vars, v x = w x) → φ.Holds v → φ.Holds w
  | .eq0 e, h, hφ | .ne0 e, h, hφ => by
    simp only [Fact.Holds, Fact.vars] at hφ h ⊢; rwa [← Term.eval_congr h]
  | .range e lo hi, h, hφ | .set e lo, h, hφ => by
    simp only [Fact.Holds, Fact.vars] at hφ h ⊢; rwa [← Term.rep_congr h]
  | .irange e L H, h, hφ => by
    simp only [Fact.Holds, Fact.vars] at hφ h ⊢; rwa [← Poly.intVal_congr h]
  | .onehot xs, h, hφ => by
    simp only [Fact.Holds, Fact.vars] at hφ h ⊢
    obtain ⟨i, hi, hall⟩ := hφ
    exact ⟨i, hi, fun j hj => by rw [← h _ (List.getElem_mem hj), hall j hj]⟩
  | .gated g e lo hi, h, hφ => by
    simp only [Fact.Holds, Fact.vars, List.mem_append] at hφ h ⊢
    rw [← Term.eval_congr fun x hx => h x (.inl hx), ← Term.rep_congr fun x hx => h x (.inr hx)]
    exact hφ
  | .anyof os, h, hφ => by
    simp only [Fact.Holds, Fact.vars] at hφ h ⊢
    exact Fact.anyHolds_of_congr h hφ
  | .bottom, _, hφ => hφ
  | .case f c a b, h, hφ => by
    simp only [Fact.Holds, Fact.vars, List.mem_cons, List.mem_append, Branch.eval] at hφ h ⊢
    rw [← h f (.inl rfl), hφ, Term.eval_congr fun x hx => h x (.inr (.inl (.inl hx))),
      Branch.eval_congr fun x hx => h x (.inr (.inl (.inr hx))),
      Branch.eval_congr fun x hx => h x (.inr (.inr hx))]

theorem Fact.allHold_of_congr :
    ∀ {φs : List Fact}, (∀ x ∈ Fact.varsAll φs, v x = w x) → AllHold v φs → AllHold w φs
  | [], _, _ => trivial
  | φ :: φs, h, hφ => by
    simp only [Fact.varsAll, List.mem_append] at h
    exact ⟨Fact.holds_of_congr (fun x hx => h x (.inl hx)) hφ.1,
      Fact.allHold_of_congr (fun x hx => h x (.inr hx)) hφ.2⟩

theorem Fact.anyHolds_of_congr :
    ∀ {os : List (List Fact)}, (∀ x ∈ Fact.varsOptions os, v x = w x) →
      AnyHolds v os → AnyHolds w os
  | [], _, hφ => hφ
  | G :: Gs, h, hφ => by
    simp only [Fact.varsOptions, List.mem_append] at h
    rcases hφ with hG | hGs
    · exact .inl (Fact.allHold_of_congr (fun x hx => h x (.inl hx)) hG)
    · exact .inr (Fact.anyHolds_of_congr (fun x hx => h x (.inr hx)) hGs)
end

/-- A fact holds in v exactly when it holds in w, if v and w agree on its variables. -/
theorem Fact.holds_congr {φ : Fact} (h : ∀ x ∈ φ.vars, v x = w x) : φ.Holds v ↔ φ.Holds w :=
  ⟨Fact.holds_of_congr h, Fact.holds_of_congr fun x hx => (h x hx).symm⟩

end Frame

/-- Changing v at a variable a fact does not mention keeps the fact true or false. -/
theorem Fact.holds_update {p : Nat} {v : Nat → ZMod p} {φ : Fact} {x : Nat} (hx : x ∉ φ.vars)
    (a : ZMod p) : φ.Holds (Function.update v x a) ↔ φ.Holds v :=
  Fact.holds_congr fun y hy => by
    have : y ≠ x := fun h => hx (h ▸ hy)
    simp [this]

/-! ## Lawful valuations -/

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | (k, b') :: l, h => by
    rw [List.lookup_cons] at h
    by_cases hk : a = k
    · subst hk; simp at h; simp [h]
    · have : (a == k) = false := by simpa using hk
      simp only [this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-- x is no inverse variable, and no inverse's polynomial mentions it. -/
def Cert.freeOfInverses (c : Cert) (x : Nat) : Bool :=
  (c.inverses.lookup x).isNone && c.inverses.all fun id => !(Poly.vars id.2).contains x

/-- Changing a lawful valuation at a variable that is no inverse and in no inverse's
polynomial keeps it lawful. -/
theorem Cert.Lawful.update {c : Cert} {v : Nat → ZMod c.p} (hv : c.Lawful v) {x : Nat}
    (hx : c.freeOfInverses x = true) (a : ZMod c.p) : c.Lawful (Function.update v x a) := by
  simp only [Cert.freeOfInverses, Bool.and_eq_true, Option.isNone_iff_eq_none,
    List.all_eq_true] at hx
  obtain ⟨hnone, hall⟩ := hx
  intro i d hd
  have hix : i ≠ x := by rintro rfl; rw [hnone] at hd; cases hd
  have hdx : x ∉ Poly.vars d := by
    have := hall _ (lookup_mem hd)
    simpa using this
  rw [Function.update_of_ne hix, hv i d hd]
  congr 1
  exact Poly.eval_congr fun y hy => by
    have : y ≠ x := fun h => hdx (h ▸ hy)
    simp [this]

/-! ## Polynomials at constant values

`ZMod p` computes, so `decide (Poly.eval (valuationOf p σ) e = 0)` is a check that runs. -/

/-- The valuation that gives each variable of σ its value there (the first, if σ lists it
twice), and every other variable 0. -/
def valuationOf (p : Nat) (σ : List (Nat × Int)) (x : Nat) : ZMod p := ((σ.lookup x).getD 0 : Int)

/-- e with each variable of σ replaced by its value there (the first, if σ lists it
twice), in normal form. -/
def Poly.substVals (p : Nat) (σ : List (Nat × Int)) (e : Poly) : Poly :=
  σ.foldl (fun e xa => Poly.subst p xa.1 [(xa.2, [])] e) e

/-- v, with each variable of σ given its value there. -/
def override {p : Nat} (v : Nat → ZMod p) (σ : List (Nat × Int)) (x : Nat) : ZMod p :=
  match σ.lookup x with
  | some a => a
  | none => v x

theorem Poly.eval_substVals {p : Nat} :
    ∀ (σ : List (Nat × Int)) (v : Nat → ZMod p) (e : Poly),
      Poly.eval v (Poly.substVals p σ e) = Poly.eval (override v σ) e
  | [], v, e => by
    simp only [Poly.substVals, List.foldl_nil]
    congr 1
  | (x, a) :: σ, v, e => by
    show Poly.eval v (Poly.substVals p σ (Poly.subst p x [(a, [])] e)) = _
    rw [Poly.eval_substVals σ v, Poly.eval_subst]
    congr 1
    funext y
    by_cases hy : y = x
    · subst hy; simp [override]
    · have : (y == x) = false := by simpa using hy
      simp [override, List.lookup_cons, this, hy]

/-! ## N(e) for an affine e -/

/-- Every term of e has degree at most 1. -/
def Poly.isAffine (e : Poly) : Bool := e.all fun t => decide (Mono.degree t.2 ≤ 1)

/-- The signed value of c is congruent to c. -/
theorem signed_cast (p : Nat) (c : Int) : ((signed p c : Int) : ZMod p) = (c : ZMod p) := by
  unfold signed
  dsimp only
  split
  · exact ZMod.intCast_mod c p
  · push_cast; simp

/-- The signed value of c lies in (−p/2, p/2), for an odd p. -/
theorem signed_bounds {p : Nat} (hp : p % 2 = 1) (c : Int) :
    -(p : Int) < 2 * signed p c ∧ 2 * signed p c < p := by
  have h0 := Int.emod_nonneg c (show (p : Int) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos c (show (0 : Int) < p by omega)
  unfold signed; dsimp only
  split <;> omega

/-- The only multiple of p in (−p, p) is 0. -/
theorem int_eq_zero_of_cast {p : Nat} {N : Int} (h : (N : ZMod p) = 0) (h1 : -(p : Int) < N)
    (h2 : N < p) : N = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd N p).mp h) (abs_lt.mpr ⟨h1, h2⟩)

section Affine

variable {p : Nat} (v : Nat → ZMod p)

theorem cast_sum_map (xs : List Nat) (f : Nat → Int) :
    (((xs.map f).sum : Int) : ZMod p) = (xs.map fun x => (f x : ZMod p)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- A sum over a list without repeats, of a function that is 0 but at y in the list. -/
theorem sum_map_single {R : Type} [AddCommMonoid R] {f : Nat → R} {y : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → y ∈ xs → (∀ x, x ≠ y → f x = 0) → (xs.map f).sum = f y
  | x :: xs, hn, hy, hf => by
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons]
    by_cases hxy : x = y
    · subst hxy
      have : (xs.map f).sum = 0 := by
        rw [List.sum_eq_zero]
        intro r hr
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
        exact hf z fun h => hn.1 (h ▸ hz)
      rw [this, add_zero]
    · rw [hf x hxy, zero_add]
      exact sum_map_single hn.2 ((List.mem_cons.mp hy).resolve_left (Ne.symm hxy)) hf

theorem Mono.degree_cons (x k : Nat) (m : Mono) :
    Mono.degree ((x, k) :: m) = k + Mono.degree m := by
  simp [Mono.degree]

theorem Mono.deg_cons (x k : Nat) (m : Mono) (y : Nat) :
    Mono.deg ((x, k) :: m) y = (if x = y then k else 0) + Mono.deg m y := by
  simp [Mono.deg]

/-- A monomial of degree 0 is 1, and gives no variable a positive exponent. -/
theorem Mono.of_degree_zero : ∀ {m : Mono}, Mono.degree m = 0 →
    Mono.eval v m = 1 ∧ ∀ y, Mono.deg m y = 0
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | (x, k) :: m, h => by
    rw [Mono.degree_cons] at h
    obtain ⟨he, hd⟩ := Mono.of_degree_zero (m := m) (by omega)
    have hk : k = 0 := by omega
    subst hk
    refine ⟨by simp [he], fun y => ?_⟩
    rw [Mono.deg_cons, hd]; simp

/-- A monomial of degree 1 is one variable y. -/
theorem Mono.of_degree_one : ∀ {m : Mono}, Mono.degree m = 1 →
    ∃ y ∈ m.map (·.1), Mono.eval v m = v y ∧ Mono.deg m y = 1 ∧ ∀ z, z ≠ y → Mono.deg m z = 0
  | [], h => by simp [Mono.degree] at h
  | (x, k) :: m, h => by
    rw [Mono.degree_cons] at h
    rcases Nat.lt_or_ge k 1 with hk | hk
    · have hk0 : k = 0 := by omega
      subst hk0
      obtain ⟨y, hy, he, hd, hz⟩ := Mono.of_degree_one (m := m) (by omega)
      refine ⟨y, List.mem_cons_of_mem _ hy, by simp [he], by rw [Mono.deg_cons, hd]; simp,
        fun z hzy => by rw [Mono.deg_cons, hz z hzy]; simp⟩
    · have hk1 : k = 1 := by omega
      subst hk1
      obtain ⟨he, hd⟩ := Mono.of_degree_zero v (m := m) (by omega)
      refine ⟨x, by simp, by simp [he], by rw [Mono.deg_cons, hd]; simp,
        fun z hzx => by rw [Mono.deg_cons, hd]; simp [Ne.symm hzx]⟩

theorem Poly.constCoeff_cons (c : Int) (m : Mono) (e : Poly) :
    Poly.constCoeff ((c, m) :: e) = (if Mono.degree m = 0 then c else 0) + Poly.constCoeff e := by
  unfold Poly.constCoeff
  by_cases h : Mono.degree m = 0 <;> simp [h]

theorem Poly.coeffOf_cons (c : Int) (m : Mono) (e : Poly) (x : Nat) :
    Poly.coeffOf ((c, m) :: e) x =
      (if Mono.degree m = 1 ∧ Mono.deg m x = 1 then c else 0) + Poly.coeffOf e x := by
  unfold Poly.coeffOf
  by_cases h : Mono.degree m = 1 ∧ Mono.deg m x = 1
  · simp [h]
  · have : (Mono.degree m == 1 && Mono.deg m x == 1) = false := by
      simpa [Bool.and_eq_true, beq_iff_eq] using h
    simp [this, h]

/-- An affine e's value: its constant coefficient, plus each variable's coefficient times
its value, summed over any list without repeats that holds e's variables. -/
theorem Poly.eval_affine (xs : List Nat) (hxs : xs.Nodup) :
    ∀ {e : Poly}, e.isAffine = true → (∀ x ∈ Poly.vars e, x ∈ xs) →
      Poly.eval v e = (Poly.constCoeff e : ZMod p) +
        (xs.map fun x => (Poly.coeffOf e x : ZMod p) * v x).sum
  | [], _, _ => by simp [Poly.constCoeff, Poly.coeffOf]
  | (c, m) :: e, ha, hv => by
    simp only [Poly.isAffine, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha
    have hve : ∀ x ∈ Poly.vars e, x ∈ xs := fun x hx => hv x (by
      simp only [Poly.vars, List.mem_dedup, List.mem_flatMap] at hx ⊢
      obtain ⟨t, ht, hx⟩ := hx
      exact ⟨t, List.mem_cons_of_mem _ ht, hx⟩)
    have hvm : ∀ x ∈ m.map (·.1), x ∈ xs := fun x hx => hv x (by
      simp only [Poly.vars, List.mem_dedup, List.mem_flatMap]
      exact ⟨(c, m), List.mem_cons_self .., hx⟩)
    rw [Poly.eval_cons, Poly.eval_affine xs hxs ha.2 hve, Poly.constCoeff_cons]
    simp only [Poly.coeffOf_cons, Int.cast_add, add_mul, List.sum_map_add]
    have key : (c : ZMod p) * Mono.eval v m =
        ((if Mono.degree m = 0 then c else 0 : Int) : ZMod p) +
        (xs.map fun x => (((if Mono.degree m = 1 ∧ Mono.deg m x = 1 then c else 0 : Int)
          : ZMod p) * v x)).sum := by
      rcases Nat.lt_or_ge (Mono.degree m) 1 with h0 | h1
      · have h0' : Mono.degree m = 0 := by omega
        obtain ⟨he, _⟩ := Mono.of_degree_zero v h0'
        rw [List.sum_eq_zero]
        · simp [he, h0']
        · intro r hr
          obtain ⟨z, -, rfl⟩ := List.mem_map.mp hr
          simp [h0']
      · have h1' : Mono.degree m = 1 := by omega
        obtain ⟨y, hy, he, hdy, hz⟩ := Mono.of_degree_one v h1'
        rw [sum_map_single hxs (hvm y hy) (fun z hzy => by simp [hz z hzy])]
        simp [he, h1', hdy]
    rw [key]; ring

/-- N(e) is congruent to e, for an affine e. -/
theorem Poly.intVal_cast [NeZero p] {e : Poly} (h : e.isAffine = true) :
    ((e.intVal v : Int) : ZMod p) = Poly.eval v e := by
  rw [Poly.eval_affine v (Poly.vars e) (List.nodup_dedup _) h fun x hx => hx, Poly.intVal]
  push_cast
  rw [cast_sum_map]
  simp [signed_cast]

end Affine

/-! ## Onehot sums -/

section Onehot

variable {p : Nat} (v : Nat → ZMod p)

theorem zipWith_sum_zero {R : Type} [NonAssocSemiring R] (g : ZMod p → R) (g0 : g 0 = 0) :
    ∀ (ws : List R) (xs : List Nat), (∀ j (hj : j < xs.length), v xs[j] = 0) →
      (List.zipWith (fun w x => w * g (v x)) ws xs).sum = 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | w :: ws, x :: xs, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons]
    have h0 : v x = 0 := by simpa using h 0 (by simp)
    rw [h0, g0, mul_zero, zero_add]
    exact zipWith_sum_zero g g0 ws xs fun j hj => h (j + 1) (by simp; omega)

theorem zipWith_sum_onehot {R : Type} [NonAssocSemiring R] (g : ZMod p → R) (g0 : g 0 = 0)
    (g1 : g 1 = 1) :
    ∀ (ws : List R) (xs : List Nat) (i : Nat), ws.length = xs.length →
      (∀ j (hj : j < xs.length), v xs[j] = if j = i then 1 else 0) →
      (List.zipWith (fun w x => w * g (v x)) ws xs).sum = ws.getD i 0
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, hl, _ | _ :: _, [], _, hl, _ => by simp at hl
  | w :: ws, x :: xs, i, hl, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons] at hl ⊢
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    cases i with
    | zero =>
      rw [h0, if_pos rfl, g1, mul_one, zipWith_sum_zero v g g0 ws xs fun j hj => by
        have := h (j + 1) (by simp; omega)
        simpa using this]
      simp
    | succ i =>
      rw [h0, if_neg (by omega), g0, mul_zero, zero_add,
        zipWith_sum_onehot g g0 g1 ws xs i (by omega) fun j hj => by
          have := h (j + 1) (by simp; omega)
          simpa using this]
      simp

/-- Where onehot(x₁, …, xₙ) holds, Σ wⱼ·g(xⱼ) is the weight of the member that is 1, for
any g with g 0 = 0 and g 1 = 1: the identity on F_p, or x ↦ ⟦x⟧ into the integers. -/
theorem onehot_sum {R : Type} [NonAssocSemiring R] (g : ZMod p → R) (g0 : g 0 = 0)
    (g1 : g 1 = 1) {xs : List Nat} (h : (Fact.onehot xs).Holds v) (ws : List R)
    (hl : ws.length = xs.length) :
    ∃ i < xs.length, (List.zipWith (fun w x => w * g (v x)) ws xs).sum = ws.getD i 0 := by
  obtain ⟨i, hi, hall⟩ := h
  exact ⟨i, hi, zipWith_sum_onehot v g g0 g1 ws xs i hl hall⟩

end Onehot

end Certificates
