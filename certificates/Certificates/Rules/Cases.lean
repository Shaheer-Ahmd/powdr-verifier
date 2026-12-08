/-
A4's and A8's rules: Cases and their cover. Their data, as certificate.py's docstring
gives it:
- CaseZero, CaseNonzero: none. The case premise f ≔ (c = 0 ? a : b), then c = 0 (c ≠ 0),
  concludes f − a = 0 (f − b = 0) for a polynomial branch, else the case fact f ≔ a (b).
- OneHotSelect: "c0" and "w": [w₁, ...], field values: the second premise's polynomial is
  c0 + Σ wᵢ·xᵢ over the onehot premise's members, in its order, 0 for a member not in it.
- OneHotLast: none. A set {0} premise follows the onehot premise for each member but the
  conclusion's, in order.
- Split: "discharges": [id₀, id₁], the Assume leaves c = 0 and c ≠ 0, one per premise.
- Cases: "vars", "cases" and "discharges": the constraints, then one set premise per
  variable, then one premise per case; see certificate.py's docstring.
- Define: "r", the internal name, and "discharges": [id], its Name leaf r − e = 0.

Entry.discharges holds "discharges", read by the parser. Split, Cases and Define are
`Rule`s, since they discharge leaves; the others are `LocalRule`s, added as `r.toRule`.
A helper only these rules use goes in the namespace `Certificates.Cases`, so that its name
meets no other family's.
-/
import Certificates.Rule
import Certificates.Facts
import Certificates.Data
import Certificates.Lemmas

namespace Certificates

namespace Cases

/-! ## Checks, one condition at a time -/

/-- A condition of a check: it passes when b holds, and fails with `why` otherwise. -/
def need (b : Bool) (why : String) : Except String Unit := if b then .ok () else .error why

/-- The last condition of a check passed: it holds. -/
theorem need_eq_ok {b : Bool} {why : String} (h : need b why = .ok ()) : b = true := by
  unfold need at h
  split at h
  · assumption
  · cases h

/-- A condition of a check passed, and so did the rest of the check, `k`. -/
theorem need_ok {b : Bool} {why : String} {k : Unit → Except String Unit}
    (h : (need b why >>= k) = .ok ()) : b = true ∧ k () = .ok () := by
  unfold need at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- A check that reads a value first passed: the read gave a value `a`, and the rest of the
check passed with it. -/
theorem bind_ok {α : Type} {x : Except String α} {f : α → Except String Unit}
    (h : (x >>= f) = .ok ()) : ∃ a, x = .ok a ∧ f a = .ok () := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## Leaves -/

/-- The fact of the leaf l, when l is an entry of rule `kind`. -/
def leafFact? (c : Cert) (kind : String) (l : Nat) : Option Fact :=
  match c.entry? l with
  | some L => if L.rule = kind then some L.fact else none
  | none => none

/-- Leaf l holds in v when its fact does. -/
theorem leafHolds_of_leafFact? {c : Cert} {kind : String} {l : Nat} {φ : Fact}
    {v : Nat → ZMod c.p} (h : leafFact? c kind l = some φ) (hφ : φ.Holds v) :
    LeafHolds c v l := by
  intro L hL
  unfold leafFact? at h
  rw [hL] at h
  dsimp only at h
  split at h
  · cases h; exact hφ
  · cases h

/-- A last premise q, of the fact φ, whose leaves `ds` the entry discharges: φ holds in a
lawful valuation in which the leaves the entry rests on hold, and the leaves of `ds` too. -/
theorem holds_of_discharged {c : Cert} {below : Nat → List Nat} {e : Entry}
    (hleaf : isLeaf e.rule = false) {q : Nat} {ds : List Nat} {φ : Fact}
    (hmem : (q, ds) ∈ (e.premises.drop (e.premises.length - e.discharges.length)).zip
      e.discharges)
    (hφ : Follows c (below q) φ) {v : Nat → ZMod c.p} (hv : c.Lawful v)
    (hl : ∀ l ∈ e.restsOn below, LeafHolds c v l) (hds : ∀ l ∈ ds, LeafHolds c v l) :
    φ.Holds v :=
  hφ v hv fun l hlq => by
    by_cases hld : l ∈ ds
    · exact hds l hld
    · exact hl l ((mem_restsOn hleaf).mpr (.inr ⟨(q, ds), hmem, hlq, hld⟩))

/-- One premise, of the fact φ. -/
theorem forall₂_one {R : Nat → Fact → Prop} :
    ∀ {qs : List Nat} {φ : Fact}, List.Forall₂ R qs [φ] → ∃ q, qs = [q] ∧ R q φ
  | [q], _, .cons h .nil => ⟨q, rfl, h⟩

/-- Two premises, of the facts φ₀ and φ₁. -/
theorem forall₂_two {R : Nat → Fact → Prop} :
    ∀ {qs : List Nat} {φ₀ φ₁ : Fact}, List.Forall₂ R qs [φ₀, φ₁] →
      ∃ q₀ q₁, qs = [q₀, q₁] ∧ R q₀ φ₀ ∧ R q₁ φ₁
  | [q₀, q₁], _, _, .cons h₀ (.cons h₁ .nil) => ⟨q₀, q₁, rfl, h₀, h₁⟩

/-! ## Lists by position -/

/-- A pair of a zip is the members of the two lists at one position. -/
theorem mem_zip_getElem {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β}
    (h : (a, b) ∈ xs.zip ys) :
    ∃ i, ∃ (h₁ : i < xs.length) (h₂ : i < ys.length), xs[i] = a ∧ ys[i] = b := by
  obtain ⟨i, hi, hab⟩ := List.getElem_of_mem h
  rw [List.length_zip] at hi
  rw [List.getElem_zip] at hab
  simp only [Prod.mk.injEq] at hab
  exact ⟨i, by omega, by omega, hab.1, hab.2⟩

/-- The members of two lists at one position are a pair of their zip. -/
theorem getElem_mem_zip {α β : Type} {xs : List α} {ys : List β} {i : Nat}
    (h₁ : i < xs.length) (h₂ : i < ys.length) : (xs[i], ys[i]) ∈ xs.zip ys := by
  have hi : i < (xs.zip ys).length := by rw [List.length_zip]; omega
  have := List.getElem_mem hi
  rwa [List.getElem_zip] at this

/-- In V zipped with f's values on V, each variable has its value. -/
theorem eq_of_mem_zip_map {α β : Type} (f : α → β) :
    ∀ {V : List α} {x : α} {k : β}, (x, k) ∈ V.zip (V.map f) → k = f x
  | y :: V, x, k, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rfl
    · exact eq_of_mem_zip_map f h

/-- In V zipped with f's values on V, a variable of V is found with its value. -/
theorem lookup_zip_map (f : Nat → Int) :
    ∀ {V : List Nat} {x : Nat}, x ∈ V → (V.zip (V.map f)).lookup x = some (f x)
  | y :: V, x, hx => by
    simp only [List.map_cons, List.zip_cons_cons]
    rw [List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : (x == y) = false := by simpa using hxy
      simp only [this]
      exact lookup_zip_map f ((List.mem_cons.mp hx).resolve_left hxy)

end Cases

open Cases

/-! ## CaseZero and CaseNonzero

f ≔ (c = 0 ? a : b) and c = 0 give f ≔ a; with c ≠ 0, f ≔ b. f ≔ a is f − a = 0 when a is
a polynomial, and the Case f ≔ a when a is a Case. -/

namespace Cases

/-- φ is f ≔ a: an equation e = 0 with e ≡ f − a for a polynomial a, the Case f ≔ a itself
for a Case a. -/
def isDefOf (p f : Nat) (a : Branch) (φ : Fact) : Bool :=
  match a, φ with
  | .term t, .eq0 u => Poly.equiv p (u.toPoly p) (Poly.var f ++ Poly.neg (t.toPoly p))
  | .term _, _ => false
  | .case c a' b', φ => Fact.beq φ (.case f c a' b')

theorem isDefOf_holds {p f : Nat} {a : Branch} {φ : Fact} (v : Nat → ZMod p)
    (h : isDefOf p f a φ = true) (hf : v f = a.eval v) : φ.Holds v := by
  unfold isDefOf at h
  split at h
  · rename_i t u
    have := Poly.equiv_sound v h
    simp only [Term.eval_toPoly, Poly.eval_append, Poly.eval_var, Poly.eval_neg] at this
    simp only [Fact.Holds, this, hf, Branch.eval]
    ring
  · cases h
  · rename_i c a' b' _
    rw [Fact.eq_of_beq h]
    exact hf

end Cases

def checkCaseZero (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem with
  | [.case f g a _, .eq0 g'] => do
    need (Term.equiv c.p g' g)
      "CaseZero: the second premise is not the case's condition c = 0"
    need (isDefOf c.p f a e.fact) "CaseZero: the conclusion is not f := a"
  | _ => .error "CaseZero reads a Case f := (c = 0 ? a : b), then c = 0"

theorem checkCaseZero_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkCaseZero c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkCaseZero at h
  split at h
  · rename_i f g a b g'
    obtain ⟨hg, h⟩ := need_ok h
    have hdef := need_eq_ok h
    simp only [AllHold, Fact.Holds, and_true] at hp
    obtain ⟨hf, hz⟩ := hp
    have hg0 : g.eval v = 0 := by rw [← Term.equiv_eval v hg, hz]
    refine isDefOf_holds v hdef ?_
    rw [hf]; simp [Branch.eval, hg0]
  · cases h

def caseZeroRule : LocalRule where
  name := "CaseZero"
  check := checkCaseZero
  sound c e prem _ h v _ hp := checkCaseZero_sound c e prem h v hp

def checkCaseNonzero (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem with
  | [.case f g _ b, .ne0 g'] => do
    need (Term.equiv c.p g' g)
      "CaseNonzero: the second premise is not the case's condition c != 0"
    need (isDefOf c.p f b e.fact) "CaseNonzero: the conclusion is not f := b"
  | _ => .error "CaseNonzero reads a Case f := (c = 0 ? a : b), then c != 0"

theorem checkCaseNonzero_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkCaseNonzero c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkCaseNonzero at h
  split at h
  · rename_i f g a b g'
    obtain ⟨hg, h⟩ := need_ok h
    have hdef := need_eq_ok h
    simp only [AllHold, Fact.Holds, and_true] at hp
    obtain ⟨hf, hnz⟩ := hp
    have hg0 : g.eval v ≠ 0 := by rw [← Term.equiv_eval v hg]; exact hnz
    refine isDefOf_holds v hdef ?_
    rw [hf]; simp [Branch.eval, hg0]
  · cases h

def caseNonzeroRule : LocalRule where
  name := "CaseNonzero"
  check := checkCaseNonzero
  sound c e prem _ h v _ hp := checkCaseNonzero_sound c e prem h v hp

/-! ## OneHotSelect: onehot(x₁, …, xₙ) and c₀ + Σ wᵢ·xᵢ = 0 give xᵢ ∈ {0}, for wᵢ ≠ −c₀

Data "c0" and "w", one weight per member, in the onehot fact's order. The member xⱼ that is
1 makes the sum c₀ + wⱼ, so a member whose weight makes it nonzero is not that member. -/

namespace Cases

/-- The value of Σ wᵢ·xᵢ, as a polynomial: the sum of each weight times its variable's. -/
theorem eval_weighted {p : Nat} (v : Nat → ZMod p) :
    ∀ (ws : List Int) (xs : List Nat),
      Poly.eval v (List.zipWith (fun w x => (w, [(x, 1)])) ws xs) =
        (List.zipWith (fun w x => w * v x) (ws.map (Int.cast : Int → ZMod p)) xs).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | w :: ws, x :: xs => by
    simp only [List.zipWith_cons_cons, Poly.eval_cons, Mono.eval_cons, Mono.eval_nil, pow_one,
      mul_one, List.map_cons, List.sum_cons, eval_weighted v ws xs]

/-- The conclusion's variable is a member xᵢ with c₀ + wᵢ ≠ 0. -/
def selects (p : Nat) (c0 : Int) (ws : List Int) (xs : List Nat) (u : Term) : Bool :=
  match Term.asVar? p u with
  | some x => (xs.zip ws).any fun (y, w) => y == x && (c0 + w) % (p : Int) != 0
  | none => false

end Cases

def checkOneHotSelect (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.onehot xs, .eq0 t], .set u D => do
    let c0 ← Data.int e "c0"
    let ws ← Data.ints e "w"
    need (ws.length == xs.length) "OneHotSelect: data \"w\" has not one weight per member"
    need (Poly.equiv c.p (t.toPoly c.p)
        ((c0, []) :: List.zipWith (fun w x => (w, [(x, 1)])) ws xs))
      "OneHotSelect: the second premise's polynomial is not c0 + sum w_i * x_i"
    need (decide (D = [0])) "OneHotSelect concludes a set {0}"
    need (selects c.p c0 ws xs u)
      "OneHotSelect: the conclusion is not x_i in {0} for a member x_i with w_i != -c0"
  | _, _ => .error "OneHotSelect reads onehot(x_1, ..., x_n), then c0 + sum w_i * x_i = 0, \
      and concludes x_i in {0}"

theorem checkOneHotSelect_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkOneHotSelect c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkOneHotSelect at h
  split at h
  · rename_i xs t u D hfact
    obtain ⟨c0, -, h⟩ := bind_ok h
    obtain ⟨ws, -, h⟩ := bind_ok h
    obtain ⟨hlen, h⟩ := need_ok h
    obtain ⟨heq, h⟩ := need_ok h
    obtain ⟨hD, h⟩ := need_ok h
    have hsel := need_eq_ok h
    simp only [beq_iff_eq] at hlen
    simp only [decide_eq_true_eq] at hD
    subst hD
    simp only [AllHold, Fact.Holds, and_true] at hp
    obtain ⟨⟨k, hk, hall⟩, ht⟩ := hp
    -- the sum is c₀ + wₖ, and it is 0
    have hsum := Poly.equiv_sound v heq
    rw [Term.eval_toPoly, ht, Poly.eval_cons, Mono.eval_nil, mul_one, eval_weighted] at hsum
    have hone := zipWith_sum_onehot v (R := ZMod c.p) (fun a => a) rfl rfl
      (ws.map (Int.cast : Int → ZMod c.p)) xs k (by simp [hlen]) hall
    simp only at hone
    rw [hone] at hsum
    have hwk : k < ws.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hwk,
      Option.map_some, Option.getD_some] at hsum
    -- the conclusion's member xᵢ has c₀ + wᵢ ≠ 0, so it is not xₖ, and it is 0
    unfold selects at hsel
    split at hsel
    · rename_i x hx
      obtain ⟨⟨y, w⟩, hmem, hyw⟩ := List.any_eq_true.mp hsel
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hyw
      obtain ⟨rfl, hw⟩ := hyw
      obtain ⟨i, hi, hi', hxi, hwi⟩ := mem_zip_getElem hmem
      have hik : i ≠ k := by
        rintro rfl
        apply hw
        apply Int.emod_eq_zero_of_dvd
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [← hwi]
        exact hsum.symm
      rw [hfact]
      simp only [Fact.Holds, List.mem_singleton, Term.rep_eq_zero_iff,
        Term.eval_of_asVar? v hx]
      rw [← hxi, hall i hi, if_neg hik]
    · cases hsel
  · cases h

def oneHotSelectRule : LocalRule where
  name := "OneHotSelect"
  check := checkOneHotSelect
  sound c e prem _ h v _ hp := checkOneHotSelect_sound c e prem h v hp

/-! ## OneHotLast: onehot(x₁, …, xₙ) and xᵢ ∈ {0} for each i ≠ j give xⱼ ∈ {1}

The set premises follow the onehot one, one per member but the conclusion's, in order. -/

namespace Cases

/-- The variable x of a fact x ∈ {0}. -/
def zeroVar? (p : Nat) : Fact → Option Nat
  | .set t D => if D = [0] then Term.asVar? p t else none
  | _ => none

theorem zeroVar?_sound {p : Nat} (v : Nat → ZMod p) {φ : Fact} {x : Nat}
    (h : zeroVar? p φ = some x) (hφ : φ.Holds v) : v x = 0 := by
  unfold zeroVar? at h
  split at h
  · rename_i t D
    split at h
    · rename_i hD
      subst hD
      simp only [Fact.Holds, List.mem_singleton, Term.rep_eq_zero_iff] at hφ
      rwa [Term.eval_of_asVar? v h] at hφ
    · cases h
  · cases h

end Cases

def checkOneHotLast (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | .onehot xs :: zeros, .set t D => do
    need (decide (D = [1])) "OneHotLast concludes a set {1}"
    match Term.asVar? c.p t with
    | some x => do
      need (decide (x ∈ xs))
        "OneHotLast: the conclusion's variable is not a member of the onehot premise"
      need (decide (zeros.map (zeroVar? c.p) = (xs.filter (· != x)).map some))
        "OneHotLast: the premises after the onehot one are not x_i in {0} for each other \
          member, in order"
    | none => .error "OneHotLast: the conclusion is not about a variable"
  | _, _ => .error "OneHotLast reads onehot(x_1, ..., x_n), then x_i in {0} for each member \
      but one, and concludes x_j in {1}"

theorem checkOneHotLast_sound (c : Cert) (hwf : c.Wf) (e : Entry) (prem : List Fact)
    (h : checkOneHotLast c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  haveI := hwf.one_lt
  unfold checkOneHotLast at h
  split at h
  · rename_i xs zeros t D hfact
    obtain ⟨hD, h⟩ := need_ok h
    simp only [decide_eq_true_eq] at hD
    split at h
    · rename_i x hx
      obtain ⟨-, h⟩ := need_ok h
      have hz := need_eq_ok h
      simp only [decide_eq_true_eq] at hz
      simp only [AllHold] at hp
      obtain ⟨⟨k, hk, hall⟩, hzeros⟩ := hp
      have hk1 : v xs[k] = 1 := by rw [hall k hk, if_pos rfl]
      -- the member that is 1 is x: any other is 0
      have hxk : xs[k] = x := by
        by_contra hne
        have hmem : some xs[k] ∈ zeros.map (zeroVar? c.p) := by
          rw [hz]
          exact List.mem_map_of_mem
            (List.mem_filter.mpr ⟨List.getElem_mem hk, by simpa using hne⟩)
        obtain ⟨φ, hφ, hφx⟩ := List.mem_map.mp hmem
        have h0 := zeroVar?_sound v hφx ((allHold_iff v).mp hzeros φ hφ)
        rw [hk1] at h0
        exact one_ne_zero h0
      rw [hfact, hD]
      simp only [Fact.Holds, List.mem_singleton]
      rw [Term.rep_eq_iff v (by norm_num) (by have := hwf.two_lt; omega),
        Term.eval_of_asVar? v hx, ← hxk, hk1]
      simp
    · cases h
  · cases h

def oneHotLastRule : LocalRule where
  name := "OneHotLast"
  check := checkOneHotLast
  sound c e prem hwf h v _ hp := checkOneHotLast_sound c hwf e prem h v hp

/-! ## Split: Γ, c = 0 ⊢ φ and Γ, c ≠ 0 ⊢ φ give Γ ⊢ φ

Data "discharges": [id₀, id₁], the Assume leaves c = 0 and c ≠ 0, one per premise. -/

def checkSplit (c : Cert) (_ : Nat → List Nat) (e : Entry) (prem : List Fact) :
    Except String Unit :=
  match e.discharges, prem with
  | [[l₀], [l₁]], [φ₀, φ₁] => do
    need (Fact.beq φ₀ e.fact && Fact.beq φ₁ e.fact)
      "Split: a premise's fact is not the conclusion's"
    match leafFact? c "Assume" l₀, leafFact? c "Assume" l₁ with
    | some (.eq0 g₀), some (.ne0 g₁) =>
      need (Term.equiv c.p g₀ g₁) "Split: the two assumptions are about different polynomials"
    | _, _ => .error "Split: data \"discharges\" does not name the Assume leaves c = 0 and c != 0"
  | _, _ => .error "Split reads two premises, and data \"discharges\" names one leaf per premise"

theorem checkSplit_sound (c : Cert) (below : Nat → List Nat) (e : Entry) (prem : List Fact)
    (hleaf : isLeaf e.rule = false) (h : checkSplit c below e prem = .ok ())
    (hprem : List.Forall₂ (fun q φ => Follows c (below q) φ) e.premises prem) :
    Follows c (e.restsOn below) e.fact := by
  intro v hv hl
  unfold checkSplit at h
  split at h
  · rename_i _ _ l₀ l₁ φ₀ φ₁ hd
    obtain ⟨hφ, h⟩ := need_ok h
    simp only [Bool.and_eq_true] at hφ
    rw [← Fact.eq_of_beq hφ.1]
    obtain ⟨q₀, q₁, hq, h₀, h₁⟩ := forall₂_two hprem
    split at h
    · rename_i g₀ g₁ hz hnz
      have hg := Term.equiv_eval v (need_eq_ok h)
      by_cases hg0 : g₀.eval v = 0
      · refine holds_of_discharged hleaf (q := q₀) (ds := [l₀]) (by simp [hq, hd]) h₀ hv hl ?_
        intro l hl'
        rw [List.mem_singleton.mp hl']
        exact leafHolds_of_leafFact? hz hg0
      · rw [Fact.eq_of_beq hφ.1, ← Fact.eq_of_beq hφ.2]
        refine holds_of_discharged hleaf (q := q₁) (ds := [l₁]) (by simp [hq, hd]) h₁ hv hl ?_
        intro l hl'
        rw [List.mem_singleton.mp hl']
        exact leafHolds_of_leafFact? hnz (by simp only [Fact.Holds]; rwa [← hg])
    · cases h
  · cases h

def splitRule : Rule where
  name := "Split"
  check := checkSplit
  sound c below e prem _ hleaf h hprem := checkSplit_sound c below e prem hleaf h hprem

/-! ## Cases: C, v ∈ D_v for each v of V, and Γ, V = a ⊢ φ for each case a give Γ ⊢ φ

Data "vars" (V), "cases" (a list of assignments, each a value per variable of V, in its
order) and "discharges" (per case, its Assume leaves). The premises are the constraints C,
each e = 0 with e over V, then v ∈ D_v for each v of V in its order, then one proof of φ
per case. Every assignment of the product of the D_v that makes each e of C zero must be
among the cases: then every model agrees on V with one case, whose assumptions hold in it.
A case's leaves are each v − a(v) = 0, for a variable v of V. -/

namespace Cases

/-- The polynomial e of a constraint e = 0 over V. -/
def constraintOver? (p : Nat) (V : List Nat) : Fact → Option Poly
  | .eq0 t =>
    if (Poly.vars (t.toPoly p)).all fun x => decide (x ∈ V) then some (t.toPoly p) else none
  | _ => none

theorem constraintOver?_sound {p : Nat} {V : List Nat} {φ : Fact} {P : Poly}
    (v : Nat → ZMod p) (h : constraintOver? p V φ = some P) (hφ : φ.Holds v) :
    (∀ x ∈ Poly.vars P, x ∈ V) ∧ Poly.eval v P = 0 := by
  unfold constraintOver? at h
  split at h
  · rename_i t
    split at h
    · rename_i hV
      cases h
      simp only [List.all_eq_true, decide_eq_true_eq] at hV
      exact ⟨hV, by rw [Term.eval_toPoly]; exact hφ⟩
    · cases h
  · cases h

/-- Every constraint's polynomial is 0 where V has the values a. -/
def holdsAt (p : Nat) (V : List Nat) (Cs : List Poly) (a : List Int) : Bool :=
  Cs.all fun P => decide (Poly.eval (valuationOf p (V.zip a)) P = 0)

/-- The variable and the set of a fact x ∈ D, for a variable x. -/
def setOf? (p : Nat) : Fact → Option (Nat × List Int)
  | .set t D => (Term.asVar? p t).map fun x => (x, D)
  | _ => none

theorem setOf?_sound {p : Nat} (v : Nat → ZMod p) {φ : Fact} {x : Nat} {D : List Int}
    (h : setOf? p φ = some (x, D)) (hφ : φ.Holds v) : ((v x).val : Int) ∈ D := by
  unfold setOf? at h
  split at h
  · rename_i t D'
    obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    simp only [Fact.Holds, Term.rep, Term.eval_of_asVar? v hy] at hφ
    exact hφ
  · cases h

/-- The sets D_v of facts v ∈ D_v, one per variable v of V, in its order. -/
def domains (p : Nat) : List Nat → List Fact → Option (List (List Int))
  | [], [] => some []
  | x :: V, φ :: φs =>
    match setOf? p φ, domains p V φs with
    | some (y, D), some Ds => if y = x then some (D :: Ds) else none
    | _, _ => none
  | _, _ => none

theorem domains_sound {p : Nat} (v : Nat → ZMod p) :
    ∀ {V : List Nat} {φs : List Fact} {Ds : List (List Int)}, domains p V φs = some Ds →
      AllHold v φs →
      List.Forall₂ (fun a D => a ∈ D) (V.map fun x => ((v x).val : Int)) Ds
  | [], [], Ds, h, _ => by
    simp only [domains, Option.some.injEq] at h
    subst h
    exact .nil
  | x :: V, φ :: φs, Ds, h, hp => by
    simp only [domains] at h
    split at h
    · rename_i y D Ds' hs hd
      split at h
      · rename_i hyx
        subst hyx
        cases h
        exact .cons (setOf?_sound v hs hp.1) (domains_sound v hd hp.2)
      · cases h
    · cases h
  | [], _ :: _, _, h, _ => by simp [domains] at h
  | _ :: _, [], _, h, _ => by simp [domains] at h

/-- The product of the sets: every list with a member of each, in order. -/
def product : List (List Int) → List (List Int)
  | [] => [[]]
  | D :: Ds => D.flatMap fun a => (product Ds).map (a :: ·)

theorem mem_product :
    ∀ {a : List Int} {Ds : List (List Int)}, List.Forall₂ (fun x D => x ∈ D) a Ds →
      a ∈ product Ds
  | [], [], .nil => by simp [product]
  | x :: a, D :: Ds, .cons hx ha => by
    simp only [product, List.mem_flatMap, List.mem_map]
    exact ⟨x, hx, a, mem_product ha, rfl⟩

/-- The leaf l is an Assume leaf x − k = 0, for a variable x of V and its value k in the
case a. -/
def caseLeaf (c : Cert) (V : List Nat) (a : List Int) (l : Nat) : Bool :=
  match leafFact? c "Assume" l with
  | some (.eq0 t) =>
    (V.zip a).any fun (x, k) => Poly.equiv c.p (t.toPoly c.p) [(1, [(x, 1)]), (-k, [])]
  | _ => false

theorem caseLeaf_sound {c : Cert} (hwf : c.Wf) {V : List Nat} {l : Nat}
    (v : Nat → ZMod c.p) (h : caseLeaf c V (V.map fun x => ((v x).val : Int)) l = true) :
    LeafHolds c v l := by
  haveI := hwf.neZero
  unfold caseLeaf at h
  split at h
  · rename_i t ht
    obtain ⟨⟨x, k⟩, hmem, hxk⟩ := List.any_eq_true.mp h
    have hk := eq_of_mem_zip_map _ hmem
    subst hk
    refine leafHolds_of_leafFact? ht ?_
    have := Poly.equiv_sound v hxk
    simp only [Term.eval_toPoly, Poly.eval_cons, Mono.eval_cons, Mono.eval_nil, pow_one,
      mul_one, Int.cast_one, one_mul, Poly.eval_nil, add_zero, Int.cast_neg,
      Int.cast_natCast, ZMod.natCast_zmod_val] at this
    simp only [Fact.Holds, this, add_neg_cancel]
  · cases h

end Cases

def checkCases (c : Cert) (_ : Nat → List Nat) (e : Entry) (prem : List Fact) :
    Except String Unit := do
  let V ← Data.vars c e "vars"
  let cases ← Data.intLists e "cases"
  need (e.discharges.length == cases.length)
    "Cases: data \"discharges\" has not one list of leaves per case"
  need (V.length + cases.length ≤ prem.length)
    "Cases: fewer premises than one set per variable and one proof per case"
  let nC := prem.length - V.length - cases.length
  let Cs := (prem.take nC).filterMap (constraintOver? c.p V)
  need (Cs.length == nC) "Cases: a constraint is not e = 0 with e over data \"vars\""
  match domains c.p V ((prem.drop nC).take V.length) with
  | none => .error "Cases: the premises after the constraints are not v in D_v, one per \
      variable of data \"vars\", in order"
  | some Ds => do
    need ((product Ds).all fun a => !holdsAt c.p V Cs a || decide (a ∈ cases))
      "Cases: an assignment that satisfies the constraints is not among data \"cases\""
    need ((prem.drop (nC + V.length)).all (Fact.beq · e.fact))
      "Cases: a case proves another fact than the conclusion"
    need ((cases.zip e.discharges).all fun (a, ds) => ds.all (caseLeaf c V a))
      "Cases: a discharged leaf is not an Assume leaf v - a(v) = 0 of its case"

theorem checkCases_sound (c : Cert) (hwf : c.Wf) (below : Nat → List Nat) (e : Entry)
    (prem : List Fact) (hleaf : isLeaf e.rule = false) (h : checkCases c below e prem = .ok ())
    (hprem : List.Forall₂ (fun q φ => Follows c (below q) φ) e.premises prem) :
    Follows c (e.restsOn below) e.fact := by
  haveI := hwf.neZero
  intro v hv hl
  unfold checkCases at h
  obtain ⟨V, -, h⟩ := bind_ok h
  obtain ⟨cases, -, h⟩ := bind_ok h
  obtain ⟨hdl, h⟩ := need_ok h
  obtain ⟨hlen, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  split at h
  · cases h
  rename_i Ds hDs
  obtain ⟨hprod, h⟩ := need_ok h
  obtain ⟨hsubs, h⟩ := need_ok h
  have hleaves := need_eq_ok h
  simp only [beq_iff_eq] at hdl
  simp only [decide_eq_true_eq] at hlen
  have hplen := hprem.length_eq
  -- the constraints and the sets: premises the entry rests on
  have hk : e.premises.length - e.discharges.length =
      (prem.length - V.length - cases.length) + V.length := by omega
  have hfirst : AllHold v (prem.take (e.premises.length - e.discharges.length)) :=
    allHold_of_forall₂ hv (List.forall₂_take _ hprem) fun q hq l hlq =>
      hl l ((mem_restsOn hleaf).mpr (.inl ⟨q, hq, hlq⟩))
  rw [hk, List.take_add] at hfirst
  obtain ⟨hcons, hsets⟩ := (allHold_append v).mp hfirst
  -- V's values in v: an assignment of the product that satisfies the constraints
  have hvals := mem_product (domains_sound v hDs hsets)
  have hval : ∀ x ∈ V, valuationOf c.p (V.zip (V.map fun x => ((v x).val : Int))) x = v x := by
    intro x hx
    simp [valuationOf, lookup_zip_map _ hx]
  have hC : holdsAt c.p V ((prem.take (prem.length - V.length - cases.length)).filterMap
      (constraintOver? c.p V)) (V.map fun x => ((v x).val : Int)) = true := by
    simp only [holdsAt, List.all_eq_true, decide_eq_true_eq]
    intro P hP
    obtain ⟨φ, hφ, hφP⟩ := List.mem_filterMap.mp hP
    obtain ⟨hPV, hP0⟩ := constraintOver?_sound v hφP ((allHold_iff v).mp hcons φ hφ)
    rw [← hP0]
    exact Poly.eval_congr fun x hx => hval x (hPV x hx)
  have hin := List.all_eq_true.mp hprod _ hvals
  simp only [hC, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hin
  -- the case of v, and its proof
  obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hin
  have hjd : j < e.discharges.length := by omega
  have hjq : j < (e.premises.drop (e.premises.length - e.discharges.length)).length := by
    simp; omega
  have hjφ : j < (prem.drop (e.premises.length - e.discharges.length)).length := by
    simp; omega
  have hF := (List.forall₂_drop _ hprem).get hjq hjφ
  simp only [List.get_eq_getElem] at hF
  have hφ : (prem.drop (e.premises.length - e.discharges.length))[j] = e.fact := by
    apply Fact.eq_of_beq
    refine List.all_eq_true.mp hsubs _ ?_
    rw [← hk]
    exact List.getElem_mem hjφ
  rw [hφ] at hF
  refine holds_of_discharged hleaf (getElem_mem_zip hjq hjd) hF hv hl ?_
  intro l hlj
  have hcase := List.all_eq_true.mp hleaves _ (getElem_mem_zip hj hjd)
  simp only [List.all_eq_true] at hcase
  have := hcase l hlj
  rw [hcj] at this
  exact caseLeaf_sound hwf v this

def casesRule : Rule where
  name := "Cases"
  check := checkCases
  sound c below e prem hwf hleaf h hprem := checkCases_sound c hwf below e prem hleaf h hprem

/-! ## Define: Γ, r − e = 0 ⊢ φ gives Γ ⊢ φ, for r ∉ vars(e), in no fact of Γ, not in φ

Data "r", the internal name, and "discharges": [id], its Name leaf r − e = 0. Γ is the
leaves the entry still rests on. Every lawful valuation extends to r by giving r the value
of e: r is no inverse and in no inverse's polynomial, so the extension stays lawful, and it
keeps Γ and φ, which do not mention r. -/

def checkDefine (c : Cert) (below : Nat → List Nat) (e : Entry) (prem : List Fact) :
    Except String Unit := do
  let r ← Data.var c e "r"
  match e.discharges, prem with
  | [[l]], [φ] => do
    need (Fact.beq φ e.fact) "Define: the premise's fact is not the conclusion's"
    match leafFact? c "Name" l with
    | some (.eq0 t) => do
      need (decide (r ∉ Poly.vars (Poly.norm c.p (Poly.var r ++ Poly.neg (t.toPoly c.p)))))
        "Define: the Name leaf is not r - e = 0 with r not in e"
      need (decide (r ∉ e.fact.vars)) "Define: r occurs in the conclusion"
      need (c.freeOfInverses r)
        "Define: r is an inverse, or occurs in an inverse's polynomial"
      need ((e.restsOn below).all fun l' =>
          match c.entry? l' with
          | some L => decide (r ∉ L.fact.vars)
          | none => false)
        "Define: r occurs in a leaf the conclusion still rests on"
    | _ => .error "Define: data \"discharges\" does not name a Name leaf r - e = 0"
  | _, _ => .error "Define reads one premise, and data \"discharges\" names one leaf"

theorem checkDefine_sound (c : Cert) (below : Nat → List Nat) (e : Entry) (prem : List Fact)
    (hleaf : isLeaf e.rule = false) (h : checkDefine c below e prem = .ok ())
    (hprem : List.Forall₂ (fun q φ => Follows c (below q) φ) e.premises prem) :
    Follows c (e.restsOn below) e.fact := by
  intro v hv hl
  unfold checkDefine at h
  replace h := bind_ok h
  obtain ⟨r, -, h⟩ := h
  split at h
  · rename_i l φ hd
    obtain ⟨hφ, h⟩ := need_ok h
    obtain ⟨q, hq, hF⟩ := forall₂_one hprem
    rw [Fact.eq_of_beq hφ] at hF
    split at h
    · rename_i t ht
      obtain ⟨hbody, h⟩ := need_ok h
      obtain ⟨hfact, h⟩ := need_ok h
      obtain ⟨hinv, h⟩ := need_ok h
      have hrest := need_eq_ok h
      simp only [decide_eq_true_eq] at hbody hfact
      -- v, with r given the value of e
      generalize hb : Poly.norm c.p (Poly.var r ++ Poly.neg (t.toPoly c.p)) = body at hbody
      let w := Function.update v r (Poly.eval v body)
      have hw : c.Lawful w := hv.update hinv _
      have hbw : Poly.eval w body = Poly.eval v body :=
        Poly.eval_congr fun x hx => by
          have : x ≠ r := by rintro rfl; exact hbody hx
          simp [w, this]
      have hname : LeafHolds c w l := by
        refine leafHolds_of_leafFact? ht ?_
        have h1 : Poly.eval w body = w r - t.eval w := by
          rw [← hb]; simp [sub_eq_add_neg]
        have h2 : w r = Poly.eval v body := by simp [w]
        simp only [Fact.Holds]
        rw [hbw, ← h2] at h1
        linear_combination h1
      have hlw : ∀ l' ∈ e.restsOn below, LeafHolds c w l' := by
        intro l' hl' L hL
        have := List.all_eq_true.mp hrest l' hl'
        rw [hL] at this
        simp only [decide_eq_true_eq] at this
        exact (Fact.holds_update this _).mpr (hl l' hl' L hL)
      have := holds_of_discharged hleaf (q := q) (ds := [l]) (by simp [hq, hd]) hF hw hlw
        (by simpa using hname)
      exact (Fact.holds_update hfact _).mp this
    · cases h
  · cases h

def defineRule : Rule where
  name := "Define"
  check := checkDefine
  sound c below e prem _ hleaf h hprem := checkDefine_sound c below e prem hleaf h hprem

/-- The rules of this file. -/
def caseRules : List Rule :=
  [caseZeroRule.toRule, caseNonzeroRule.toRule, oneHotSelectRule.toRule,
    oneHotLastRule.toRule, splitRule, casesRule, defineRule]

end Certificates
