/-
A2's rules Zero, Match and Rewrite: each its check, and the check's soundness.
-/
import Certificates.Rule
import Certificates.Facts

namespace Certificates

/-! ## Zero: e = 0, for e ≡ 0 -/

def checkZero (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [], .eq0 t =>
    if Poly.isZero c.p (t.toPoly c.p) then .ok ()
    else .error "Zero: the conclusion's polynomial is not ≡ 0"
  | _, _ => .error "Zero has no premises and concludes e = 0"

theorem checkZero_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkZero c e prem = .ok ()) (v : Nat → ZMod c.p) : e.fact.Holds v := by
  unfold checkZero at h
  split at h
  · rename_i t hf
    split at h
    · rename_i hz
      rw [hf]
      simpa [Fact.Holds] using Poly.isZero_sound v hz
    · cases h
  · cases h

def zeroRule : LocalRule where
  name := "Zero"
  check := checkZero
  sound c e prem _ h v _ _ := checkZero_sound c e prem h v

/-! ## Match: e′ = 0 gives e = 0, for e ≡ c·e′ (data "c") -/

def checkMatch (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact, e.data.getObjValAs? Int "c" with
  | [.eq0 t'], .eq0 t, .ok k =>
    if Poly.equiv c.p (t.toPoly c.p) (Poly.scale k (t'.toPoly c.p)) then .ok ()
    else .error s!"Match: the conclusion's polynomial is not {k} times the premise's"
  | [.eq0 _], .eq0 _, .error _ => .error "Match: data \"c\" is not an integer"
  | _, _, _ => .error "Match reads one equation e' = 0 and concludes e = 0"

theorem checkMatch_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkMatch c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkMatch at h
  split at h
  · rename_i t' t k hf _
    split at h
    · rename_i heq
      simp only [AllHold, Fact.Holds, and_true] at hp
      have := Poly.equiv_sound v heq
      rw [Poly.eval_scale, Term.eval_toPoly, Term.eval_toPoly, hp, mul_zero] at this
      rw [hf]; exact this
    · cases h
  · cases h
  · cases h

def matchRule : LocalRule where
  name := "Match"
  check := checkMatch
  sound c e prem _ h v _ hp := checkMatch_sound c e prem h v hp

/-! ## Rewrite: x − t = 0 and φ give φ′, for φ[x ≔ t] ≡ φ′[x ≔ t], with no integer range in φ

The first premise is an equation E = 0 and data "x" names x; t is x − E, so E = 0 gives x
the value of t. (x may occur in t: E = 0 gives x the value of t either way.) `Fact.agree`
compares φ and φ′ place by place, and fails on an integer range, even inside an AnyOf. -/

/-- φ holds an integer range, perhaps inside an AnyOf: only for the message. -/
partial def Fact.hasIntRange : Fact → Bool
  | .irange .. => true
  | .anyof os => os.any (·.any Fact.hasIntRange)
  | _ => false

/-- Two polynomials agree once x is replaced by t in both. -/
def rewriteSame (p x : Nat) (t : Poly) (a b : Term) : Bool :=
  Poly.equiv p (Poly.subst p x t (a.toPoly p)) (Poly.subst p x t (b.toPoly p))

def checkRewrite (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.data.getObjValAs? Nat "x" with
  | [.eq0 eq, φ], .ok x =>
    let t := Poly.norm c.p (Poly.var x ++ Poly.neg (eq.toPoly c.p))
    if Fact.agree (rewriteSame c.p x t) φ e.fact then .ok ()
    else if φ.hasIntRange || e.fact.hasIntRange then
      .error "Rewrite: the fact holds an integer range, whose N(e) depends on how e is written"
    else
      .error s!"Rewrite: the fact and the conclusion differ once {c.names[x]?.getD s!"variable {x}"} is replaced"
  | [.eq0 _, _], .error _ => .error "Rewrite: data \"x\" is not a variable"
  | _, _ => .error "Rewrite reads an equation x - t = 0, then the fact it rewrites"

theorem rewriteSame_eval {p x : Nat} {t : Poly} (v : Nat → ZMod p)
    (hx : v x = Poly.eval v t) (a b : Term) (h : rewriteSame p x t a b = true) :
    a.eval v = b.eval v := by
  have := Poly.equiv_sound v h
  rwa [Poly.eval_subst_self v hx, Poly.eval_subst_self v hx, Term.eval_toPoly,
    Term.eval_toPoly] at this

theorem checkRewrite_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkRewrite c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkRewrite at h
  split at h
  · rename_i eq φ x _
    dsimp only at h
    split at h
    · rename_i hagree
      simp only [AllHold, Fact.Holds, and_true] at hp
      obtain ⟨heq, hφ⟩ := hp
      have hx : v x = Poly.eval v (Poly.norm c.p (Poly.var x ++ Poly.neg (eq.toPoly c.p))) := by
        simp [heq]
      exact Fact.agree_holds v (rewriteSame_eval v hx) φ e.fact hagree hφ
    · split at h <;> cases h
  · cases h
  · cases h

def rewriteRule : LocalRule where
  name := "Rewrite"
  check := checkRewrite
  sound c e prem _ h v _ hp := checkRewrite_sound c e prem h v hp

/-- The rules of this file. -/
def equalityRules : List Rule := [zeroRule.toRule, matchRule.toRule, rewriteRule.toRule]

end Certificates
