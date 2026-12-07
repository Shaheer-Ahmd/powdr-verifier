/-
What a rule's check must provide: a computable check of one entry, and a proof that an
entry it accepts is sound. The core loop (Check.lean) runs the checks in order; the main
theorem (Soundness.lean) uses only the proofs.

An entry is sound when its fact holds in every lawful valuation in which the facts of the
leaves it rests on hold (`Follows`). A lawful valuation gives each inverse variable the
inverse of its polynomial's value, as every model's `Cert.value` does.
-/
import Certificates.Semantics

namespace Certificates

/-- The global conditions `check` verifies before reading any entry: p is a prime above 2,
entry ids increase, and no inverse's polynomial mentions an inverse variable. -/
def Cert.Wf (c : Cert) : Prop :=
  c.p.Prime ∧ 2 < c.p ∧ c.entries.Pairwise (fun a b => a.id < b.id) ∧
    ∀ i d, c.inverses.lookup i = some d → ∀ x ∈ Poly.vars d, c.inverses.lookup x = none

/-- A valuation that gives each inverse variable the inverse of its polynomial's value. -/
def Cert.Lawful (c : Cert) (v : Nat → ZMod c.p) : Prop :=
  ∀ i d, c.inverses.lookup i = some d → v i = (Poly.eval v d)⁻¹

/-- The fact of leaf l holds in v. -/
def LeafHolds (c : Cert) (v : Nat → ZMod c.p) (l : Nat) : Prop :=
  ∀ leaf, c.entry? l = some leaf → leaf.fact.Holds v

/-- φ holds in every lawful valuation in which the facts of the leaves `ls` hold. -/
def Follows (c : Cert) (ls : List Nat) (φ : Fact) : Prop :=
  ∀ v : Nat → ZMod c.p, c.Lawful v → (∀ l ∈ ls, LeafHolds c v l) → φ.Holds v

/-- A rule: its name, its check, and the check's soundness. The check gets the
certificate, `below` (for each premise, the leaves it rests on), the entry, and its
premises' facts in order. Soundness: if each premise's fact follows from its leaves, the
entry's fact follows from the leaves the entry rests on (`Entry.restsOn`). -/
structure Rule where
  name : String
  check : Cert → (Nat → List Nat) → Entry → List Fact → Except String Unit
  sound : ∀ (c : Cert) (below : Nat → List Nat) (e : Entry) (prem : List Fact),
    c.Wf → isLeaf e.rule = false → check c below e prem = .ok () →
    List.Forall₂ (fun q φ => Follows c (below q) φ) e.premises prem →
    Follows c (e.restsOn below) e.fact

/-- A rule whose conclusion holds wherever its premises hold: every rule but Split, Cases
and Define. Its check sees the premises' facts only. -/
structure LocalRule where
  name : String
  check : Cert → Entry → List Fact → Except String Unit
  sound : ∀ (c : Cert) (e : Entry) (prem : List Fact),
    c.Wf → check c e prem = .ok () →
    ∀ v : Nat → ZMod c.p, c.Lawful v → AllHold v prem → e.fact.Holds v

/-! ## Leaves, by membership -/

theorem mem_union (l : Nat) (xs ys : List Nat) : l ∈ union xs ys ↔ l ∈ xs ∨ l ∈ ys := by
  fun_induction union xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys _ ih => simp only [List.mem_cons, ih]; tauto
  | case4 x xs y ys _ _ ih => simp only [List.mem_cons, ih]; tauto
  | case5 x xs y ys h1 h2 ih =>
    have : x = y := by omega
    subst this
    simp only [List.mem_cons, ih]; tauto

theorem mem_foldr_union (l : Nat) :
    ∀ Ls : List (List Nat), l ∈ Ls.foldr union [] ↔ ∃ L ∈ Ls, l ∈ L
  | [] => by simp
  | L :: Ls => by simp [mem_union, mem_foldr_union l Ls]

/-- The leaves an entry that is not a leaf rests on: those of each of its first premises,
and those of each of its last premises that the premise's list in "discharges" does not
hold. -/
theorem mem_restsOn {below : Nat → List Nat} {e : Entry} (hleaf : isLeaf e.rule = false)
    {l : Nat} :
    l ∈ e.restsOn below ↔
      (∃ q ∈ e.premises.take (e.premises.length - e.discharges.length), l ∈ below q) ∨
      (∃ qg ∈ (e.premises.drop (e.premises.length - e.discharges.length)).zip e.discharges,
        l ∈ below qg.1 ∧ l ∉ qg.2) := by
  simp only [Entry.restsOn, hleaf, Bool.false_eq_true, if_false, mem_foldr_union,
    List.mem_append, List.mem_map]
  constructor
  · rintro ⟨L, ⟨q, hq, rfl⟩ | ⟨qg, hqg, rfl⟩, hl⟩
    · exact .inl ⟨q, hq, hl⟩
    · exact .inr ⟨qg, hqg, by simpa using hl⟩
  · rintro (⟨q, hq, hl⟩ | ⟨qg, hqg, hl⟩)
    · exact ⟨_, .inl ⟨q, hq, rfl⟩, hl⟩
    · exact ⟨_, .inr ⟨qg, hqg, rfl⟩, by simpa using hl⟩

/-- An entry that discharges nothing rests on every leaf of each premise. -/
theorem mem_restsOn_of_premise {below : Nat → List Nat} {e : Entry}
    (hleaf : isLeaf e.rule = false) (hd : e.discharges = []) {q l : Nat}
    (hq : q ∈ e.premises) (hl : l ∈ below q) : l ∈ e.restsOn below :=
  (mem_restsOn hleaf).mpr (.inl ⟨q, by simpa [hd] using hq, hl⟩)

theorem allHold_of_forall₂ {c : Cert} {below : Nat → List Nat} {v : Nat → ZMod c.p}
    (hv : c.Lawful v) :
    ∀ {qs : List Nat} {prem : List Fact},
      List.Forall₂ (fun q φ => Follows c (below q) φ) qs prem →
      (∀ q ∈ qs, ∀ l ∈ below q, LeafHolds c v l) → AllHold v prem
  | _, _, .nil, _ => by simp [AllHold]
  | q :: qs, φ :: prem, .cons hφ hrest, hl => by
    exact ⟨hφ v hv (hl q (List.mem_cons_self ..)),
      allHold_of_forall₂ hv hrest fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')⟩

/-- A local rule as a rule: its check also requires that the entry discharges nothing. -/
def LocalRule.toRule (r : LocalRule) : Rule where
  name := r.name
  check c _ e prem :=
    if e.discharges.isEmpty then r.check c e prem
    else .error s!"{r.name} discharges no leaves, but data \"discharges\" lists some"
  sound c below e prem hwf hleaf h hprem v hv hl := by
    by_cases hd : e.discharges.isEmpty = true
    · simp only [hd, if_true] at h
      rw [List.isEmpty_iff] at hd
      exact r.sound c e prem hwf h v hv (allHold_of_forall₂ hv hprem
        fun q hq l hl' => hl l (mem_restsOn_of_premise hleaf hd hq hl'))
    · simp [hd] at h

end Certificates
