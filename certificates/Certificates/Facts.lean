/-
Comparing two facts place by place: `Fact.agree same φ ψ` says that φ and ψ are facts of
the same kind, with the same sets and constants, and that `same` holds of their
polynomials place by place. A variable of a onehot fact, and the defined variable of a
Case, count as polynomials. An integer range never agrees, since N(e) depends on how e is
written. `Fact.agree_holds`: if `same` relates only polynomials of equal value, then ψ
holds wherever φ does.
-/
import Certificates.Poly

-- The linter does not see that a mutual block's theorems use `hs` through each other.
set_option linter.unusedSectionVars false

namespace Certificates

/-- The variable x, as a term. -/
def Term.var (x : Nat) : Term := .poly (Poly.var x)

/-- Two lists of variables, compared place by place. -/
def agreeVars (same : Term → Term → Bool) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => same (Term.var x) (Term.var y) && agreeVars same xs ys
  | _, _ => false

/-- Two branches of a Case, compared place by place. -/
def Branch.agree (same : Term → Term → Bool) : Branch → Branch → Bool
  | .term a, .term b => same a b
  | .case c a b, .case c' a' b' => same c c' && Branch.agree same a a' && Branch.agree same b b'
  | _, _ => false

/-- Two lists of integers with the same members. -/
def sameSet (D D' : List Int) : Bool := D.all (· ∈ D') && D'.all (· ∈ D)

mutual
/-- Two facts, compared place by place. -/
def Fact.agree (same : Term → Term → Bool) : Fact → Fact → Bool
  | .eq0 a, .eq0 b => same a b
  | .ne0 a, .ne0 b => same a b
  | .range a lo hi, .range b lo' hi' => same a b && lo == lo' && hi == hi'
  | .set a D, .set b D' => same a b && sameSet D D'
  | .onehot xs, .onehot ys => agreeVars same xs ys
  | .gated g a lo hi, .gated g' b lo' hi' => same g g' && same a b && lo == lo' && hi == hi'
  | .anyof os, .anyof os' => Fact.agreeOptions same os os'
  | .bottom, .bottom => true
  | .case f c a b, .case f' c' a' b' =>
    same (Term.var f) (Term.var f') && same c c' && Branch.agree same a a' &&
      Branch.agree same b b'
  | _, _ => false

/-- Two lists of facts, compared place by place. -/
def Fact.agreeAll (same : Term → Term → Bool) : List Fact → List Fact → Bool
  | [], [] => true
  | φ :: φs, ψ :: ψs => Fact.agree same φ ψ && Fact.agreeAll same φs ψs
  | _, _ => false

/-- Two lists of options, compared place by place. -/
def Fact.agreeOptions (same : Term → Term → Bool) : List (List Fact) → List (List Fact) → Bool
  | [], [] => true
  | G :: Gs, H :: Hs => Fact.agreeAll same G H && Fact.agreeOptions same Gs Hs
  | _, _ => false
end

@[simp] theorem Term.eval_var {p : Nat} (v : Nat → ZMod p) (x : Nat) :
    (Term.var x).eval v = v x := by
  simp [Term.var, Term.eval, Poly.eval, Poly.var, Mono.eval]

section Lemmas

variable {p : Nat} (v : Nat → ZMod p) {same : Term → Term → Bool}
  (hs : ∀ a b, same a b = true → a.eval v = b.eval v)
include hs

theorem agreeVars_eval :
    ∀ {xs ys : List Nat}, agreeVars same xs ys = true →
      ∃ hl : xs.length = ys.length, ∀ (j : Nat) (h : j < xs.length), v xs[j] = v ys[j]
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: xs, y :: ys, h => by
    simp only [agreeVars, Bool.and_eq_true] at h
    obtain ⟨hl, hj⟩ := agreeVars_eval h.2
    refine ⟨by simp [hl], fun j hj' => ?_⟩
    cases j with
    | zero =>
      have := hs _ _ h.1
      simpa using this
    | succ j => simpa using hj j (by simpa using hj')
  | [], _ :: _, h => by simp [agreeVars] at h
  | _ :: _, [], h => by simp [agreeVars] at h

theorem Branch.agree_eval :
    ∀ {a b : Branch}, Branch.agree same a b = true → a.eval v = b.eval v
  | .term a, .term b, h => by simpa [Branch.agree, Branch.eval] using hs a b h
  | .case c a b, .case c' a' b', h => by
    simp only [Branch.agree, Bool.and_eq_true] at h
    obtain ⟨⟨hc, ha⟩, hb⟩ := h
    simp only [Branch.eval, hs c c' hc, Branch.agree_eval ha, Branch.agree_eval hb]
  | .term _, .case _ _ _, h => by simp [Branch.agree] at h
  | .case _ _ _, .term _, h => by simp [Branch.agree] at h

theorem Term.rep_eq {a b : Term} (h : same a b = true) : a.rep v = b.rep v := by
  simp [Term.rep, hs a b h]

mutual
theorem Fact.agree_holds :
    ∀ (φ ψ : Fact), Fact.agree same φ ψ = true → φ.Holds v → ψ.Holds v
  | .eq0 a, ψ, h, hφ => by
    cases ψ <;> simp only [Fact.agree, Bool.false_eq_true] at h
    simp only [Fact.Holds] at hφ ⊢; rwa [← hs _ _ h]
  | .ne0 a, ψ, h, hφ => by
    cases ψ <;> simp only [Fact.agree, Bool.false_eq_true] at h
    simp only [Fact.Holds] at hφ ⊢; rwa [← hs _ _ h]
  | .range a lo hi, ψ, h, hφ => by
    cases ψ <;> simp only [Fact.agree, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ha, rfl⟩, rfl⟩ := h
    simp only [Fact.Holds] at hφ ⊢; rwa [← Term.rep_eq v hs ha]
  | .set a D, ψ, h, hφ => by
    cases ψ <;> simp only [Fact.agree, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, sameSet, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, hD, -⟩ := h
    simp only [Fact.Holds] at hφ ⊢
    rw [← Term.rep_eq v hs ha]; exact hD _ hφ
  | .irange _ _ _, ψ, h, _ => by
    cases ψ <;> simp [Fact.agree] at h
  | .onehot xs, ψ, h, hφ => by
    cases ψ <;> simp only [Fact.agree, Bool.false_eq_true] at h
    rename_i ys
    obtain ⟨hl, hj⟩ := agreeVars_eval v hs h
    simp only [Fact.Holds] at hφ ⊢
    obtain ⟨i, hi, hall⟩ := hφ
    refine ⟨i, hl ▸ hi, fun j hj' => ?_⟩
    rw [← hall j (hl ▸ hj'), hj j (hl ▸ hj')]
  | .gated g a lo hi, ψ, h, hφ => by
    cases ψ <;> simp only [Fact.agree, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hg, ha⟩, rfl⟩, rfl⟩ := h
    simp only [Fact.Holds] at hφ ⊢
    rw [← hs _ _ hg, ← Term.rep_eq v hs ha]; exact hφ
  | .anyof os, ψ, h, hφ => by
    cases ψ <;> simp only [Fact.agree, Bool.false_eq_true] at h
    simp only [Fact.Holds] at hφ ⊢
    exact Fact.agreeOptions_holds _ _ h hφ
  | .bottom, ψ, h, hφ => by
    simp [Fact.Holds] at hφ
  | .case f c a b, ψ, h, hφ => by
    cases ψ <;> simp only [Fact.agree, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, hc⟩, ha⟩, hb⟩ := h
    simp only [Fact.Holds, Branch.eval] at hφ ⊢
    have hf' := hs _ _ hf
    simp only [Term.eval_var] at hf'
    rw [← hf', hφ, hs _ _ hc, Branch.agree_eval v hs ha, Branch.agree_eval v hs hb]

theorem Fact.agreeAll_holds :
    ∀ (G H : List Fact), Fact.agreeAll same G H = true → AllHold v G → AllHold v H
  | [], [], _, _ => by simp [AllHold]
  | φ :: G, ψ :: H, h, hG => by
    simp only [Fact.agreeAll, Bool.and_eq_true] at h
    simp only [AllHold] at hG ⊢
    exact ⟨Fact.agree_holds φ ψ h.1 hG.1, Fact.agreeAll_holds G H h.2 hG.2⟩
  | [], _ :: _, h, _ => by simp [Fact.agreeAll] at h
  | _ :: _, [], h, _ => by simp [Fact.agreeAll] at h

theorem Fact.agreeOptions_holds :
    ∀ (os os' : List (List Fact)), Fact.agreeOptions same os os' = true →
      AnyHolds v os → AnyHolds v os'
  | [], [], _, hφ => by simp [AnyHolds] at hφ
  | G :: Gs, H :: Hs, h, hφ => by
    simp only [Fact.agreeOptions, Bool.and_eq_true] at h
    simp only [AnyHolds] at hφ ⊢
    rcases hφ with hG | hGs
    · exact .inl (Fact.agreeAll_holds G H h.1 hG)
    · exact .inr (Fact.agreeOptions_holds Gs Hs h.2 hGs)
  | [], _ :: _, h, _ => by simp [Fact.agreeOptions] at h
  | _ :: _, [], h, _ => by simp [Fact.agreeOptions] at h
end

end Lemmas

end Certificates
