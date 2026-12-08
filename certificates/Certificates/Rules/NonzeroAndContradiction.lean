/-
A5's rules, on disjunction and contradiction, and A6's, on nonzero polynomials. Their data,
as certificate.py's docstring gives it:
- AnyOf: "i", the index of the option whose facts the premises are, in its order.
- ExFalso, EmptySet, EmptyRange, Conflict: none. Conflict reads e ≠ 0, then e = 0.
- NonzeroConst: none.
- NonzeroMul: none. The conclusion's polynomial is the product of the premises'.
- Cancel: none. The first premise's polynomial is the conclusion's times the second's.
- Roots: "c" and "factors": [[a, b], ...], the premise's polynomial being c times the
  product of the a·x + b.
- UnitCancel: "inverses": [i, ...], the variable whose inverse each d ≠ 0 premise's
  polynomial d is, in order, and "cofactors": [h, ...], one per d: with q the conclusion's
  polynomial and q' the last premise's, (∏ d)·q − q' = Σ h·(d·i − 1).

Each rule is a `LocalRule` (Rule.lean), added to `nonzeroRules` as `r.toRule`. A helper
only these rules use goes in the namespace `Certificates.Nonzero`, so that its name meets
no other family's.
-/
import Certificates.Rule
import Certificates.Facts
import Certificates.Data
import Certificates.Lemmas

namespace Certificates

/-! ## Helpers -/

namespace Nonzero

/-- `.ok ()` when b holds, else the error `why`. -/
def need (b : Bool) (why : String) : Except String Unit := if b then .ok () else .error why

theorem need_ok {b : Bool} {why : String} (h : need b why = .ok ()) : b = true := by
  unfold need at h
  split at h
  · assumption
  · cases h

/-- A check of two steps passes when the first gives a value and the rest passes on it. -/
theorem bind_eq_ok {α : Type} {x : Except String α} {f : α → Except String Unit} :
    (x >>= f) = .ok () ↔ ∃ a, x = .ok a ∧ f a = .ok () := by
  cases x with
  | error w => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => (by cases h; exact h')⟩

/-- An integer that p does not divide is not 0 in F_p. -/
theorem cast_ne_zero {p : Nat} {k : Int} (h : k % (p : Int) ≠ 0) : (k : ZMod p) ≠ 0 :=
  fun hk => h (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk))

/-- An integer that p divides is 0 in F_p. -/
theorem cast_eq_zero {p : Nat} {k : Int} (h : k % (p : Int) = 0) : (k : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr (Int.dvd_of_emod_eq_zero h)

/-- c·(a₁·x + b₁)⋯(aₙ·x + bₙ), in normal form. -/
def rootsPoly (p : Nat) (k : Int) (x : Nat) (fs : List (Int × Int)) : Poly :=
  fs.foldr (fun ab acc => Poly.mul p [(ab.1, [(x, 1)]), (ab.2, [])] acc) [(k, [])]

theorem eval_rootsPoly {p : Nat} (v : Nat → ZMod p) (k : Int) (x : Nat) :
    ∀ fs : List (Int × Int), Poly.eval v (rootsPoly p k x fs) =
      (k : ZMod p) * (fs.map fun ab => (ab.1 : ZMod p) * v x + ab.2).prod
  | [] => by simp [rootsPoly]
  | ab :: fs => by
    have := eval_rootsPoly v k x fs
    simp only [rootsPoly, List.foldr_cons] at this ⊢
    rw [Poly.eval_mul, this]
    simp only [Poly.eval_cons, Mono.eval_cons, Mono.eval_nil, Poly.eval_nil, List.map_cons,
      List.prod_cons]
    ring

/-- The polynomials of a list of facts d ≠ 0, if each is one. -/
def ne0Terms : List Fact → Option (List Term)
  | [] => some []
  | φ :: φs =>
    match φ, ne0Terms φs with
    | .ne0 d, some ds => some (d :: ds)
    | _, _ => none

theorem ne0Terms_holds {p : Nat} {v : Nat → ZMod p} :
    ∀ {φs : List Fact} {ds : List Term}, ne0Terms φs = some ds → AllHold v φs →
      ∀ d ∈ ds, d.eval v ≠ 0
  | [], ds, h, _ => by
    simp only [ne0Terms, Option.some.injEq] at h; subst h; simp
  | φ :: φs, ds, h, hφ => by
    simp only [ne0Terms] at h
    split at h
    · rename_i d ds' hds
      cases h
      intro d' hd'
      rcases List.mem_cons.mp hd' with rfl | hd'
      · exact hφ.1
      · exact ne0Terms_holds hds hφ.2 d' hd'
    · cases h

/-- ∏ d, in normal form. -/
def prodPoly (p : Nat) : List Term → Poly
  | [] => Poly.one
  | d :: ds => Poly.mul p (d.toPoly p) (prodPoly p ds)

/-- A product of terms none of which is 0 is not 0. -/
theorem eval_prodPoly_ne {p : Nat} [_root_.Fact p.Prime] (v : Nat → ZMod p) :
    ∀ ds : List Term, (∀ d ∈ ds, d.eval v ≠ 0) → Poly.eval v (prodPoly p ds) ≠ 0
  | [], _ => by simp [prodPoly]
  | d :: ds, h => by
    simp only [prodPoly, Poly.eval_mul, Term.eval_toPoly]
    exact mul_ne_zero (h d List.mem_cons_self)
      (eval_prodPoly_ne v ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))

/-- Σ h·(d·i − 1), over the triples ((d, i), h). -/
def unitsPoly (p : Nat) : List ((Term × Nat) × Poly) → Poly
  | [] => []
  | ((d, i), h) :: us =>
    Poly.mul p h (Poly.mul p (d.toPoly p) (Poly.var i) ++ Poly.neg Poly.one) ++ unitsPoly p us

/-- Where each d·i is 1, Σ h·(d·i − 1) is 0. -/
theorem eval_unitsPoly {p : Nat} (v : Nat → ZMod p) :
    ∀ us : List ((Term × Nat) × Poly), (∀ u ∈ us, u.1.1.eval v * v u.1.2 = 1) →
      Poly.eval v (unitsPoly p us) = 0
  | [], _ => by simp [unitsPoly]
  | ((d, i), h) :: us, hu => by
    have h1 : d.eval v * v i = 1 := hu _ List.mem_cons_self
    have h2 := eval_unitsPoly v us fun u hu' => hu u (List.mem_cons_of_mem _ hu')
    simp only [unitsPoly, Poly.eval_append, Poly.eval_mul, Poly.eval_var, Poly.eval_neg,
      Poly.eval_one, Term.eval_toPoly, h1, h2]
    ring

/-- i is an inverse variable whose polynomial is ≡ d. -/
def isInverseOf (c : Cert) (d : Term) (i : Nat) : Bool :=
  match c.inverses.lookup i with
  | some D => Poly.equiv c.p (d.toPoly c.p) D
  | none => false

/-- In a lawful valuation, an inverse variable times its nonzero polynomial is 1. -/
theorem isInverseOf_mul {c : Cert} [_root_.Fact c.p.Prime] {v : Nat → ZMod c.p}
    (hv : c.Lawful v) {d : Term} {i : Nat} (h : isInverseOf c d i = true)
    (hd : d.eval v ≠ 0) : d.eval v * v i = 1 := by
  unfold isInverseOf at h
  split at h
  · rename_i D hD
    have := Poly.equiv_sound v h
    rw [Term.eval_toPoly] at this
    rw [hv i D hD, ← this]
    exact mul_inv_cancel₀ hd
  · cases h

/-- Every inverse variable of e is among `invs`. -/
def inversesListed (c : Cert) (invs : List Nat) (e : Poly) : Bool :=
  (Poly.vars (Poly.norm c.p e)).all fun x => (c.inverses.lookup x).isNone || invs.contains x

end Nonzero

/-! ## AnyOf: the facts of option i give AnyOf(G₁, …, Gₖ) (data "i")

The premises are the facts of option i, in its order, as written or ≡ place by place. -/

def checkAnyOf (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit := do
  let i ← Data.nat e "i"
  match e.fact with
  | .anyof os =>
    match os[i]? with
    | some G =>
      Nonzero.need (Fact.beqAll prem G || Fact.agreeAll (Term.equiv c.p) prem G)
        s!"AnyOf: the premises are not the facts of option {i}"
    | none => .error s!"AnyOf: there is no option {i}"
  | _ => .error "AnyOf concludes an AnyOf"

theorem checkAnyOf_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkAnyOf c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkAnyOf at h
  rw [Nonzero.bind_eq_ok] at h
  obtain ⟨i, -, h⟩ := h
  split at h
  · rename_i os hf
    split at h
    · rename_i G hG
      have hb := Nonzero.need_ok h
      rw [hf]
      simp only [Fact.Holds]
      rw [anyHolds_iff]
      refine ⟨G, List.mem_of_getElem? hG, ?_⟩
      rcases Bool.or_eq_true_iff.mp hb with hb | hb
      · rwa [← Fact.eq_of_beqAll hb]
      · exact Fact.agreeAll_holds v (fun a b h => Term.equiv_eval v h) prem G hb hp
    · cases h
  · cases h

def anyOfRule : LocalRule where
  name := "AnyOf"
  check := checkAnyOf
  sound c e prem _ h v _ hp := checkAnyOf_sound c e prem h v hp

/-! ## ExFalso: ⊥ gives any fact -/

def checkExFalso (_c : Cert) (_e : Entry) (prem : List Fact) : Except String Unit :=
  match prem with
  | [.bottom] => .ok ()
  | _ => .error "ExFalso reads ⊥"

theorem checkExFalso_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkExFalso c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkExFalso at h
  split at h
  · simp [AllHold, Fact.Holds] at hp
  · cases h

def exFalsoRule : LocalRule where
  name := "ExFalso"
  check := checkExFalso
  sound c e prem _ h v _ hp := checkExFalso_sound c e prem h v hp

/-! ## EmptySet: e ∈ ∅ gives ⊥ -/

def checkEmptySet (_c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.set _ []], .bottom => .ok ()
  | [.set _ _], .bottom => .error "EmptySet: the set is not empty"
  | _, _ => .error "EmptySet reads e ∈ ∅ and concludes ⊥"

theorem checkEmptySet_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkEmptySet c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkEmptySet at h
  split at h
  · simp [AllHold, Fact.Holds] at hp
  · cases h
  · cases h

def emptySetRule : LocalRule where
  name := "EmptySet"
  check := checkEmptySet
  sound c e prem _ h v _ hp := checkEmptySet_sound c e prem h v hp

/-! ## EmptyRange: lo ≤ e ≤ hi, with hi < lo, gives ⊥ -/

def checkEmptyRange (_c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.range _ lo hi], .bottom => Nonzero.need (decide (hi < lo)) "EmptyRange: the range is not empty"
  | _, _ => .error "EmptyRange reads lo ≤ e ≤ hi and concludes ⊥"

theorem checkEmptyRange_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkEmptyRange c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkEmptyRange at h
  split at h
  · rename_i t lo hi _
    have hlt := Nonzero.need_ok h
    simp only [decide_eq_true_eq] at hlt
    simp only [AllHold, Fact.Holds, and_true] at hp
    omega
  · cases h

def emptyRangeRule : LocalRule where
  name := "EmptyRange"
  check := checkEmptyRange
  sound c e prem _ h v _ hp := checkEmptyRange_sound c e prem h v hp

/-! ## Conflict: e ≠ 0, then e = 0, give ⊥ -/

def checkConflict (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.ne0 a, .eq0 b], .bottom =>
    Nonzero.need (Term.equiv c.p a b) "Conflict: the two polynomials are not ≡"
  | _, _ => .error "Conflict reads e ≠ 0, then e = 0, and concludes ⊥"

theorem checkConflict_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkConflict c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkConflict at h
  split at h
  · rename_i a b _
    have heq := Term.equiv_eval v (Nonzero.need_ok h)
    simp only [AllHold, Fact.Holds, and_true] at hp
    exact absurd (heq.trans hp.2) hp.1
  · cases h

def conflictRule : LocalRule where
  name := "Conflict"
  check := checkConflict
  sound c e prem _ h v _ hp := checkConflict_sound c e prem h v hp

/-! ## NonzeroConst: e ≠ 0, for e ≡ c a nonzero constant -/

def checkNonzeroConst (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [], .ne0 t =>
    match Term.asConst? c.p t with
    | some k => Nonzero.need (k % (c.p : Int) != 0) "NonzeroConst: the constant is 0"
    | none => .error "NonzeroConst: the polynomial is not a constant"
  | _, _ => .error "NonzeroConst has no premises and concludes c ≠ 0"

theorem checkNonzeroConst_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkNonzeroConst c e prem = .ok ()) (v : Nat → ZMod c.p) : e.fact.Holds v := by
  unfold checkNonzeroConst at h
  split at h
  · rename_i t hf
    split at h
    · rename_i k hk
      have hne := Nonzero.need_ok h
      simp only [bne_iff_ne, ne_eq] at hne
      rw [hf]
      simp only [Fact.Holds]
      rw [Term.eval_of_asConst? v hk]
      exact Nonzero.cast_ne_zero hne
    · cases h
  · cases h

def nonzeroConstRule : LocalRule where
  name := "NonzeroConst"
  check := checkNonzeroConst
  sound c e prem _ h v _ _ := checkNonzeroConst_sound c e prem h v

/-! ## NonzeroMul: a ≠ 0 and b ≠ 0 give e ≠ 0, for e ≡ a·b -/

def checkNonzeroMul (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.ne0 a, .ne0 b], .ne0 t =>
    Nonzero.need (Poly.equiv c.p (t.toPoly c.p) (Poly.mul c.p (a.toPoly c.p) (b.toPoly c.p)))
      "NonzeroMul: the conclusion's polynomial is not the product of the premises'"
  | _, _ => .error "NonzeroMul reads a ≠ 0 and b ≠ 0 and concludes e ≠ 0"

theorem checkNonzeroMul_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkNonzeroMul c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.fact
  unfold checkNonzeroMul at h
  split at h
  · rename_i a b t hf
    have heq := Poly.equiv_sound v (Nonzero.need_ok h)
    simp only [Poly.eval_mul, Term.eval_toPoly] at heq
    simp only [AllHold, Fact.Holds, and_true] at hp
    rw [hf]
    simp only [Fact.Holds]
    rw [heq]
    exact mul_ne_zero hp.1 hp.2
  · cases h

def nonzeroMulRule : LocalRule where
  name := "NonzeroMul"
  check := checkNonzeroMul
  sound c e prem hwf h v _ hp := checkNonzeroMul_sound c e prem hwf h v hp

/-! ## Cancel: F·G = 0, then G ≠ 0, give F = 0 -/

def checkCancel (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.eq0 fg, .ne0 g], .eq0 f =>
    Nonzero.need (Poly.equiv c.p (fg.toPoly c.p) (Poly.mul c.p (f.toPoly c.p) (g.toPoly c.p)))
      "Cancel: the first premise's polynomial is not the conclusion's times the second's"
  | _, _ => .error "Cancel reads F·G = 0, then G ≠ 0, and concludes F = 0"

theorem checkCancel_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkCancel c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.fact
  unfold checkCancel at h
  split at h
  · rename_i fg g f hf
    have heq := Poly.equiv_sound v (Nonzero.need_ok h)
    simp only [Poly.eval_mul, Term.eval_toPoly] at heq
    simp only [AllHold, Fact.Holds, and_true] at hp
    rw [hf]
    simp only [Fact.Holds]
    rw [hp.1] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_right hp.2
  · cases h

def cancelRule : LocalRule where
  name := "Cancel"
  check := checkCancel
  sound c e prem hwf h v _ hp := checkCancel_sound c e prem hwf h v hp

/-! ## Roots: F = 0 gives x ∈ {−b₁/a₁, …, −bₙ/aₙ}, for F ≡ c·(a₁·x + b₁)⋯(aₙ·x + bₙ)
(data "c" and "factors")

The conditions c ≠ 0 and each a ≠ 0 are checked mod p. The conclusion's set is the roots:
each of its values is in [0, p) and is the root of some factor, and each factor's root is
among them. -/

def checkRoots (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit := do
  let k ← Data.int e "c"
  let fs ← Data.intPairs e "factors"
  match prem, e.fact with
  | [.eq0 F], .set t values =>
    match Term.asVar? c.p t with
    | some x => do
      Nonzero.need (k % (c.p : Int) != 0) "Roots: c is 0"
      Nonzero.need (fs.all fun ab => ab.1 % (c.p : Int) != 0) "Roots: a factor's a is 0"
      Nonzero.need (Poly.equiv c.p (F.toPoly c.p) (Nonzero.rootsPoly c.p k x fs))
        "Roots: the premise's polynomial is not c times the product of the factors"
      Nonzero.need (values.all fun r => decide (0 ≤ r ∧ r < (c.p : Int)) &&
          fs.any fun ab => (ab.1 * r + ab.2) % (c.p : Int) == 0)
        "Roots: a value of the set is not in [0, p) or is no factor's root"
      Nonzero.need (fs.all fun ab => values.any fun r => (ab.1 * r + ab.2) % (c.p : Int) == 0)
        "Roots: a factor's root is not in the set"
    | none => .error "Roots: the conclusion's polynomial is not a variable"
  | _, _ => .error "Roots reads F = 0 and concludes x ∈ D"

theorem checkRoots_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkRoots c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.fact
  haveI := hwf.neZero
  unfold checkRoots at h
  rw [Nonzero.bind_eq_ok] at h
  obtain ⟨k, -, h⟩ := h
  rw [Nonzero.bind_eq_ok] at h
  obtain ⟨fs, -, h⟩ := h
  split at h
  · rename_i F t values hf
    split at h
    · rename_i x hx
      rw [Nonzero.bind_eq_ok] at h
      obtain ⟨_, h1, h⟩ := h
      rw [Nonzero.bind_eq_ok] at h
      obtain ⟨_, h2, h⟩ := h
      rw [Nonzero.bind_eq_ok] at h
      obtain ⟨_, h3, h⟩ := h
      rw [Nonzero.bind_eq_ok] at h
      obtain ⟨_, h4, h5⟩ := h
      replace h1 := Nonzero.need_ok h1
      replace h2 := Nonzero.need_ok h2
      replace h3 := Nonzero.need_ok h3
      replace h4 := Nonzero.need_ok h4
      replace h5 := Nonzero.need_ok h5
      simp only [bne_iff_ne, ne_eq] at h1
      simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h2
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        beq_iff_eq] at h4
      simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at h5
      simp only [AllHold, Fact.Holds, and_true] at hp
      -- c·∏(a·x + b) is 0, and c is not, so some factor a·x + b is 0.
      have hprod := Poly.equiv_sound v h3
      rw [Term.eval_toPoly, hp, Nonzero.eval_rootsPoly] at hprod
      have hz : (fs.map fun ab => (ab.1 : ZMod c.p) * v x + ab.2).prod = 0 :=
        (mul_eq_zero.mp hprod.symm).resolve_left (Nonzero.cast_ne_zero h1)
      obtain ⟨ab, hab, hzab⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz)
      -- That factor's root r is in the set, and x is r.
      obtain ⟨r, hr, hrab⟩ := h5 ab hab
      obtain ⟨⟨hr0, hrp⟩, -⟩ := h4 r hr
      have ha : (ab.1 : ZMod c.p) ≠ 0 := Nonzero.cast_ne_zero (h2 ab hab)
      have hroot : (ab.1 : ZMod c.p) * r + ab.2 = 0 := by
        have := Nonzero.cast_eq_zero (p := c.p) hrab
        push_cast at this
        exact this
      have hxr : v x = r := by
        have : (ab.1 : ZMod c.p) * (v x - r) = 0 := by linear_combination hzab - hroot
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
      rw [hf]
      simp only [Fact.Holds]
      have hrep : t.rep v = r :=
        (Term.rep_eq_iff v hr0 hrp).mpr (by rw [Term.eval_of_asVar? v hx, hxr])
      rw [hrep]
      exact hr
    · cases h
  · cases h

def rootsRule : LocalRule where
  name := "Roots"
  check := checkRoots
  sound c e prem hwf h v _ hp := checkRoots_sound c e prem hwf h v hp

/-! ## UnitCancel: d ≠ 0 for each d⁻¹ in q, then q′ = 0, give q = 0, for
q′ ≡ (∏ d)·q modulo the d·d⁻¹ − 1 (data "inverses" and "cofactors")

Data "inverses" lists the inverse variable i of each d ≠ 0 premise, in order: i's
polynomial in the certificate's "inverses" is ≡ d. Every inverse variable of q, expanded,
is among them; one among them need not be in q (the solver lists one whose terms in q
cancelled, as in q ≡ 0), and its d ≠ 0 only multiplies q by another nonzero factor. Data
"cofactors" gives one h per d, with (∏ d)·q − q′ ≡ Σ h·(d·i − 1). -/

def checkUnitCancel (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit := do
  let invs ← Data.vars c e "inverses"
  let hs ← Data.polys c e "cofactors"
  match Nonzero.ne0Terms (prem.take invs.length), prem.drop invs.length, e.fact with
  | some ds, [.eq0 q'], .eq0 q => do
    Nonzero.need (ds.length == invs.length && hs.length == invs.length)
      "UnitCancel: one d ≠ 0 premise and one cofactor per inverse"
    Nonzero.need ((ds.zip invs).all fun di => Nonzero.isInverseOf c di.1 di.2)
      "UnitCancel: a premise's d is not the polynomial of its inverse variable"
    Nonzero.need (Nonzero.inversesListed c invs (q.toPoly c.p))
      "UnitCancel: an inverse variable of the conclusion has no d ≠ 0 premise"
    Nonzero.need (Poly.equiv c.p
        (Poly.mul c.p (Nonzero.prodPoly c.p ds) (q.toPoly c.p) ++ Poly.neg (q'.toPoly c.p))
        (Nonzero.unitsPoly c.p ((ds.zip invs).zip hs)))
      "UnitCancel: (∏ d)·q − q' is not Σ h·(d·i − 1)"
  | _, _, _ =>
    .error "UnitCancel reads d ≠ 0 for each inverse, then q' = 0, and concludes q = 0"

theorem checkUnitCancel_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkUnitCancel c e prem = .ok ()) (v : Nat → ZMod c.p) (hv : c.Lawful v)
    (hp : AllHold v prem) : e.fact.Holds v := by
  haveI := hwf.fact
  unfold checkUnitCancel at h
  rw [Nonzero.bind_eq_ok] at h
  obtain ⟨invs, -, h⟩ := h
  rw [Nonzero.bind_eq_ok] at h
  obtain ⟨hs, -, h⟩ := h
  split at h
  · rename_i ds q' q hds hlast hf
    rw [Nonzero.bind_eq_ok] at h
    obtain ⟨_, -, h⟩ := h
    rw [Nonzero.bind_eq_ok] at h
    obtain ⟨_, h2, h⟩ := h
    rw [Nonzero.bind_eq_ok] at h
    obtain ⟨_, -, h4⟩ := h
    replace h2 := Nonzero.need_ok h2
    replace h4 := Nonzero.need_ok h4
    simp only [List.all_eq_true] at h2
    rw [allHold_iff] at hp
    -- Each d is not 0, and q′ = 0.
    have hd : ∀ d ∈ ds, d.eval v ≠ 0 :=
      Nonzero.ne0Terms_holds hds
        ((allHold_iff v).mpr fun φ hφ => hp φ (List.mem_of_mem_take hφ))
    have hq' : q'.eval v = 0 := by
      have := hp (.eq0 q') (List.mem_of_mem_drop (by rw [hlast]; exact List.mem_cons_self))
      simpa [Fact.Holds] using this
    -- Each d·i is 1, so Σ h·(d·i − 1) is 0.
    have hunits := Nonzero.eval_unitsPoly v ((ds.zip invs).zip hs) fun u hu => by
      obtain ⟨hdi, -⟩ := List.of_mem_zip (a := u.1) (b := u.2) hu
      exact Nonzero.isInverseOf_mul hv (h2 _ hdi) (hd _ (List.of_mem_zip hdi).1)
    have heq := Poly.equiv_sound v h4
    simp only [Poly.eval_append, Poly.eval_mul, Poly.eval_neg, Term.eval_toPoly, hq',
      hunits, neg_zero, add_zero] at heq
    rw [hf]
    simp only [Fact.Holds]
    exact (mul_eq_zero.mp heq).resolve_left (Nonzero.eval_prodPoly_ne v ds hd)
  · cases h

def unitCancelRule : LocalRule where
  name := "UnitCancel"
  check := checkUnitCancel
  sound c e prem hwf h v hv hp := checkUnitCancel_sound c e prem hwf h v hv hp

/-- The rules of this file. -/
def nonzeroRules : List Rule :=
  [anyOfRule.toRule, exFalsoRule.toRule, emptySetRule.toRule, emptyRangeRule.toRule,
   conflictRule.toRule, nonzeroConstRule.toRule, nonzeroMulRule.toRule, cancelRule.toRule,
   rootsRule.toRule, unitCancelRule.toRule]

end Certificates
