/-
A7's rules, on integer values. Their data, as certificate.py's docstring gives it:
- Interval: none. Its premises are one range per variable of e, in the order the
  variables occur in e's polynomial.
- IntervalGroup: "w": [w₁, ...], the signed values of the coefficients of the onehot
  premise's members in the conclusion's e, in the onehot fact's order, 0 for a member not
  in e; the first premise's polynomial r is e without the members' terms.
- ExactZero: none. The two premises' polynomials are equal once expanded.
- Reduce: none. Its premise L ≤ N(e) ≤ H has 0 ≤ L and H < p.
- NonzeroInterval: "j", with j·p < L and H < (j + 1)·p for the premise L ≤ N(G) ≤ H.
- IntBound: "x" and "w", the positive signed value of x's coefficient in the first
  premise N(e) = 0's polynomial e; the second premise's polynomial r is e without w·x.
- IntBoundGroup: "w" as for IntervalGroup, for e the first premise's (N(e) = 0)
  polynomial; the second premise's polynomial r is e without the members' terms.
- NoWrap: "c" and "d" (field values, one per range premise and per integer range
  premise), "G" (a polynomial), "T" (the index of T among a₁, …, L₁, …) and "bound".
- OneHotSum: none. The first premise's polynomial is the sum of the conclusion's members
  minus 1, and a range 0 ≤ xᵢ ≤ 1 follows for each, in order.

Each rule is a `LocalRule` (Rule.lean), added to `integerRules` as `r.toRule`. A helper
only these rules use goes in the namespace `Certificates.Integer`, so that its name meets
no other family's.

Every rule that reads N(e) from a premise checks that e is affine, and gets N(e) ≡ e from
`Poly.intVal_cast`. The rules that relate N(e) to N(r) for e ≡ r + Σ wᵢ·xᵢ (IntervalGroup,
IntBound, IntBoundGroup) do so through `Integer.intVal_add`, which reads each signed
coefficient of an affine polynomial from its values: so N(e) is never read from the order
or the form in which e is written.
-/
import Certificates.Rule
import Certificates.Facts
import Certificates.Data
import Certificates.Lemmas

namespace Certificates

namespace Integer

/-! ## Checks, one condition at a time -/

/-- A condition of a check: it passes when b holds, and fails with `msg` otherwise. -/
def need (b : Bool) (msg : String) : Except String Unit := if b then .ok () else .error msg

theorem need_ok {b : Bool} {msg : String} (h : need b msg = .ok ()) : b = true := by
  unfold need at h; split at h <;> simp_all

theorem need_bind {b : Bool} {msg : String} {α : Type} {k : Unit → Except String α} {a : α}
    (h : (need b msg >>= k) = .ok a) : b = true ∧ k () = .ok a := by
  unfold need at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- The value of an option, or the error msg if there is none. -/
def ofOption {α : Type} (o : Option α) (msg : String) : Except String α :=
  match o with
  | some a => .ok a
  | none => .error msg

theorem ofOption_ok {α : Type} {o : Option α} {msg : String} {a : α}
    (h : ofOption o msg = .ok a) : o = some a := by
  cases o with
  | some b => cases h; rfl
  | none => cases h

theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## Signed values -/

/-- w is a signed value: −p < 2·w < p. -/
def isSigned (p : Nat) (w : Int) : Bool := -(p : Int) < 2 * w && 2 * w < p

/-- The signed value of c depends only on c mod p. -/
theorem signed_congr {p : Nat} {a b : Int} (h : (a : ZMod p) = (b : ZMod p)) :
    signed p a = signed p b := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  unfold signed; rw [h]

/-- A signed value is its own signed value. -/
theorem signed_self {p : Nat} {w : Int} (h : isSigned p w = true) : signed p w = w := by
  simp only [isSigned, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  unfold signed; dsimp only
  rcases le_or_gt 0 w with hw | hw
  · rw [Int.emod_eq_of_lt hw (by omega)]; simp; omega
  · have : w % (p : Int) = w + p := by
      rw [← Int.emod_eq_of_lt (a := w + p) (b := p) (by omega) (by omega)]
      simp
    rw [this]; split <;> omega

theorem signed_zero (p : Nat) : signed p 0 = 0 := by
  simp [signed]

/-! ## ⟦x⟧ of a variable -/

theorem rep_of_asVar {p : Nat} (v : Nat → ZMod p) {t : Term} {x : Nat}
    (h : Term.asVar? p t = some x) : t.rep v = ((v x).val : Int) := by
  simp [Term.rep, Term.eval_of_asVar? v h]

/-! ## N(e) of e ≡ r + Σ wᵢ·xᵢ

An affine polynomial's coefficients can be read from its values: where every variable is
0 it is its constant coefficient, and where y is 1 and every other variable 0 it is that
plus y's coefficient. So two affine polynomials with the same values have congruent
coefficients, hence the same signed coefficients, and `intVal_add` follows with no regard
to how e and r are written. -/

section Linear

variable {p : Nat}

/-- The valuation that gives y the value 1 and every other variable 0. -/
def unitAt (p : Nat) (y : Nat) (x : Nat) : ZMod p := if x = y then 1 else 0

/-- An affine e's value where every variable is 0: its constant coefficient. -/
theorem eval_zero_of_affine {e : Poly} (h : e.isAffine = true) :
    Poly.eval (fun _ => (0 : ZMod p)) e = (e.constCoeff : ZMod p) := by
  rw [Poly.eval_affine _ (Poly.vars e) (List.nodup_dedup _) h fun x hx => hx]
  simp

/-- An affine e's value where y is 1 and every other variable 0: its constant coefficient
plus y's coefficient. -/
theorem eval_unitAt_of_affine {e : Poly} (h : e.isAffine = true) (y : Nat) :
    Poly.eval (unitAt p y) e = (e.constCoeff : ZMod p) + (e.coeffOf y : ZMod p) := by
  rw [Poly.eval_affine _ (y :: Poly.vars e).dedup (List.nodup_dedup _) h
    fun x hx => List.mem_dedup.mpr (List.mem_cons_of_mem _ hx)]
  rw [sum_map_single (List.nodup_dedup _) (List.mem_dedup.mpr (List.mem_cons_self ..))
    fun x hx => by simp [unitAt, hx]]
  simp [unitAt]

theorem Mono.mem_of_deg_ne_zero : ∀ {m : Mono} {y : Nat}, Mono.deg m y ≠ 0 → y ∈ m.map (·.1)
  | [], _, h => by simp [Mono.deg] at h
  | (x, k) :: m, y, h => by
    rw [Mono.deg_cons] at h
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, if_false, zero_add] at h
      exact List.mem_cons_of_mem _ (Mono.mem_of_deg_ne_zero h)

/-- A variable that e does not mention has coefficient 0. -/
theorem coeffOf_of_not_mem {e : Poly} {y : Nat} (hy : y ∉ Poly.vars e) : e.coeffOf y = 0 := by
  unfold Poly.coeffOf
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · rintro ⟨c, m⟩ ht hpred
    dsimp only at hpred
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    apply hy
    simp only [Poly.vars, List.mem_dedup, List.mem_flatMap]
    exact ⟨(c, m), ht, Mono.mem_of_deg_ne_zero (by rw [hpred.2]; omega)⟩

/-- Σ wᵢ·xᵢ, as a polynomial. -/
def weighted (ws : List Int) (xs : List Nat) : Poly :=
  List.zipWith (fun w x => (w, [(x, 1)])) ws xs

theorem eval_weighted (u : Nat → ZMod p) : ∀ (ws : List Int) (xs : List Nat),
    Poly.eval u (weighted ws xs) =
      (List.zipWith (fun (w : Int) x => (w : ZMod p) * u x) ws xs).sum
  | [], _ => by simp [weighted]
  | _ :: _, [] => by simp [weighted]
  | w :: ws, x :: xs => by
    have ih := eval_weighted u ws xs
    simp only [weighted] at ih ⊢
    simp only [List.zipWith_cons_cons, Poly.eval_cons, ih]
    simp

/-- The weight of x: the wᵢ of the first xᵢ that is x, or 0 if none is. -/
def weightOf (ws : List Int) (xs : List Nat) (x : Nat) : Int := ((xs.zip ws).lookup x).getD 0

theorem zipWith_eq_map_weightOf {R : Type} [Ring R] (g : Nat → R) :
    ∀ (ws : List Int) (xs : List Nat), xs.Nodup →
      (List.zipWith (fun (w : Int) x => (w : R) * g x) ws xs).sum =
        (xs.map fun x => (weightOf ws xs x : R) * g x).sum
  | [], xs, _ => by
    rw [List.sum_eq_zero (l := List.map _ xs)]
    · simp
    · intro r hr
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
      simp [weightOf]
  | _ :: _, [], _ => by simp
  | w :: ws, x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
    rw [zipWith_eq_map_weightOf g ws xs hnd.2]
    congr 1
    · simp [weightOf]
    · congr 1
      apply List.map_congr_left
      intro y hy
      have : (y == x) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun h => hnd.1 (h ▸ hy)
      simp [weightOf, List.zip_cons_cons, List.lookup_cons, this]

theorem sum_weightOf_unitAt (ws : List Int) (xs : List Nat) (hnd : xs.Nodup) (y : Nat) :
    (xs.map fun x => (weightOf ws xs x : ZMod p) * unitAt p y x).sum =
      if y ∈ xs then (weightOf ws xs y : ZMod p) else 0 := by
  split
  · rename_i hy
    rw [sum_map_single hnd hy fun x hx => by simp [unitAt, hx]]
    simp [unitAt]
  · rename_i hy
    rw [List.sum_eq_zero]
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have : x ≠ y := fun h => hy (h ▸ hx)
    simp [unitAt, this]

theorem weightOf_signed {ws : List Int} {xs : List Nat} (hp : 0 < p)
    (hws : ∀ w ∈ ws, isSigned p w = true) (y : Nat) : isSigned p (weightOf ws xs y) = true := by
  unfold weightOf
  cases hl : (xs.zip ws).lookup y with
  | none =>
    simp only [Option.getD_none, isSigned, mul_zero, Bool.and_eq_true, decide_eq_true_eq]
    omega
  | some w => exact hws w (List.of_mem_zip (lookup_mem hl)).2

/-- A sum over a list without repeats, as a sum over a finite set that holds the list,
for a function that is 0 off the list. -/
theorem list_sum_eq_finset_sum {R : Type} [AddCommMonoid R] {l : List Nat} (hl : l.Nodup)
    {S : Finset Nat} (hS : ∀ x ∈ l, x ∈ S) {f : Nat → R} (hf : ∀ x, x ∉ l → f x = 0) :
    (l.map f).sum = S.sum f := by
  rw [← List.sum_toFinset f hl]
  apply Finset.sum_subset
  · intro x hx; exact hS x (List.mem_toFinset.mp hx)
  · intro x _ hx; exact hf x fun h => hx (List.mem_toFinset.mpr h)

/-- N(e) = N(r) + Σ wᵢ·⟦xᵢ⟧, for affine e and r with e ≡ r + Σ wᵢ·xᵢ, distinct xᵢ that r
does not mention, and signed values wᵢ. -/
theorem intVal_add [NeZero p] {e r : Poly} (he : e.isAffine = true) (hr : r.isAffine = true)
    {ws : List Int} {xs : List Nat} (hnd : xs.Nodup) (hdis : ∀ x ∈ xs, x ∉ Poly.vars r)
    (hws : ∀ w ∈ ws, isSigned p w = true)
    (heq : ∀ u : Nat → ZMod p, Poly.eval u e = Poly.eval u r + Poly.eval u (weighted ws xs))
    (v : Nat → ZMod p) :
    e.intVal v = r.intVal v + (List.zipWith (fun w x => w * ((v x).val : Int)) ws xs).sum := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h0 := heq fun _ => 0
  rw [eval_zero_of_affine he, eval_zero_of_affine hr, eval_weighted,
    zipWith_eq_map_weightOf _ ws xs hnd] at h0
  simp only [mul_zero, List.map_const', List.sum_replicate, smul_zero, add_zero] at h0
  -- The constant coefficients, and each variable's, as signed values.
  have hc : signed p e.constCoeff = signed p r.constCoeff := signed_congr h0
  have hcoeff : ∀ y, signed p (e.coeffOf y) =
      signed p (r.coeffOf y) + if y ∈ xs then weightOf ws xs y else 0 := by
    intro y
    have h1 := heq (unitAt p y)
    rw [eval_unitAt_of_affine he, eval_unitAt_of_affine hr, eval_weighted,
      zipWith_eq_map_weightOf _ ws xs hnd, sum_weightOf_unitAt ws xs hnd, h0] at h1
    have hy : (e.coeffOf y : ZMod p) =
        r.coeffOf y + (if y ∈ xs then (weightOf ws xs y : ZMod p) else 0) := by
      linear_combination h1
    by_cases hyx : y ∈ xs
    · rw [coeffOf_of_not_mem (hdis y hyx)] at hy ⊢
      simp only [hyx, if_true, Int.cast_zero, zero_add] at hy ⊢
      rw [signed_zero, zero_add, signed_congr hy, signed_self (weightOf_signed hp0 hws y)]
    · simp only [hyx, if_false, add_zero] at hy ⊢
      exact signed_congr hy
  -- The three sums, over one finite set.
  have hz := zipWith_eq_map_weightOf (R := Int) (fun x => ((v x).val : Int)) ws xs hnd
  simp only [Int.cast_id] at hz
  rw [hz]
  let S := (Poly.vars e ++ Poly.vars r ++ xs).toFinset
  have hS : ∀ l : List Nat, (∀ x ∈ l, x ∈ Poly.vars e ++ Poly.vars r ++ xs) → ∀ x ∈ l, x ∈ S :=
    fun l hl x hx => List.mem_toFinset.mpr (hl x hx)
  have hE : ((Poly.vars e).map fun x => signed p (e.coeffOf x) * ((v x).val : Int)).sum =
      S.sum fun x => signed p (e.coeffOf x) * ((v x).val : Int) :=
    list_sum_eq_finset_sum (List.nodup_dedup _)
      (hS _ fun x hx => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hx))))
      fun x hx => by simp [coeffOf_of_not_mem hx, signed_zero]
  have hR : ((Poly.vars r).map fun x => signed p (r.coeffOf x) * ((v x).val : Int)).sum =
      S.sum fun x => signed p (r.coeffOf x) * ((v x).val : Int) :=
    list_sum_eq_finset_sum (List.nodup_dedup _)
      (hS _ fun x hx => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hx))))
      fun x hx => by simp [coeffOf_of_not_mem hx, signed_zero]
  have hX : (xs.map fun x => weightOf ws xs x * ((v x).val : Int)).sum =
      S.sum fun x => (if x ∈ xs then weightOf ws xs x else 0) * ((v x).val : Int) := by
    rw [← list_sum_eq_finset_sum hnd (hS _ fun x hx => List.mem_append.mpr (.inr hx))
      fun x hx => by simp [hx]]
    congr 1
    exact List.map_congr_left fun x hx => by simp [hx]
  unfold Poly.intVal
  rw [hE, hR, hX, hc, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [hcoeff x, add_mul]

end Linear

end Integer

open Integer

/-! ## Interval: lᵢ ≤ xᵢ ≤ hᵢ (each i) give
w₀ + Σ min(wᵢ·lᵢ, wᵢ·hᵢ) ≤ N(e) ≤ w₀ + Σ max(wᵢ·lᵢ, wᵢ·hᵢ), for e ≡ w₀ + Σ wᵢ·xᵢ

The premises are one range per variable of e, in the order of e's terms of degree 1, and
every term of e is a constant or a single variable. The bounds are computed as N(e) is:
over e's variables, each with the signed value of its coefficient. -/

namespace Integer

/-- A range of a variable, read as (x, lo, hi). -/
def rangeOfVar (p : Nat) : Fact → Option (Nat × Int × Int)
  | .range t lo hi => (t.asVar? p).map fun x => (x, lo, hi)
  | _ => none

theorem rangeOfVar_some {p : Nat} {φ : Fact} {x : Nat} {l h : Int}
    (hφ : rangeOfVar p φ = some (x, l, h)) : ∃ t, φ = .range t l h ∧ t.asVar? p = some x := by
  unfold rangeOfVar at hφ
  split at hφ
  · rename_i t lo hi
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hφ
    obtain ⟨y, hy, rfl, rfl, rfl⟩ := hφ
    exact ⟨t, rfl, hy⟩
  · cases hφ

/-- The variables of e's terms of degree 1, in order, if every term of e is a constant or
a single variable; none otherwise. -/
def linearVars : Poly → Option (List Nat)
  | [] => some []
  | (_, []) :: e => linearVars e
  | (_, [(x, 1)]) :: e => (linearVars e).map (x :: ·)
  | _ :: _ => none

/-- Interval's bounds w₀ + Σ min(wₓ·lₓ, wₓ·hₓ) and w₀ + Σ max(wₓ·lₓ, wₓ·hₓ), over e's
variables x, with wₓ the signed value of x's coefficient and [lₓ, hₓ] x's range in σ. -/
def intervalBounds (p : Nat) (σ : List (Nat × Int × Int)) (e : Poly) : Int × Int :=
  let w x := signed p (e.coeffOf x)
  let lh x := (σ.lookup x).getD (0, 0)
  (signed p e.constCoeff + ((Poly.vars e).map fun x => min (w x * (lh x).1) (w x * (lh x).2)).sum,
   signed p e.constCoeff + ((Poly.vars e).map fun x => max (w x * (lh x).1) (w x * (lh x).2)).sum)

theorem mul_mem_bounds {l h X w : Int} (hl : l ≤ X) (hh : X ≤ h) :
    min (w * l) (w * h) ≤ w * X ∧ w * X ≤ max (w * l) (w * h) := by
  rcases le_total 0 w with hw | hw
  · have h1 := mul_le_mul_of_nonneg_left hl hw
    have h2 := mul_le_mul_of_nonneg_left hh hw
    exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
  · have h1 := mul_le_mul_of_nonpos_left hl hw
    have h2 := mul_le_mul_of_nonpos_left hh hw
    exact ⟨le_trans (min_le_right _ _) h2, le_trans h1 (le_max_left _ _)⟩

end Integer

def checkInterval (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match e.fact with
  | .irange q L H => do
    let σ := prem.filterMap (rangeOfVar c.p)
    need (σ.length == prem.length) "Interval: a premise is not a range of a variable"
    need (linearVars q == some (σ.map (·.1)) && decide (σ.map (·.1)).Nodup)
      "Interval: the premises are not one range per variable of e, in e's order, or a term of e is neither a constant nor a variable"
    -- Implied by the condition above; the proof reads each variable's range from it.
    need ((Poly.vars q).all fun x => (σ.lookup x).isSome) "Interval: a variable of e has no range"
    let b := intervalBounds c.p σ q
    need (L == b.1 && H == b.2) s!"Interval: the bounds are [{b.1}, {b.2}], not [{L}, {H}]"
  | _ => .error "Interval reads one range per variable of e and concludes an integer range"

theorem checkInterval_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkInterval c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkInterval at h
  split at h
  · rename_i q L H hf
    obtain ⟨-, h⟩ := need_bind h
    obtain ⟨-, h⟩ := need_bind h
    obtain ⟨hall, h⟩ := need_bind h
    have hb := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    -- Each variable x of e has a range [l, h] among the premises, so wₓ·⟦x⟧ lies between
    -- min(wₓ·l, wₓ·h) and max(wₓ·l, wₓ·h).
    have key : ∀ x ∈ Poly.vars q,
        let σ := prem.filterMap (rangeOfVar c.p)
        let lh := (σ.lookup x).getD (0, 0)
        min (signed c.p (q.coeffOf x) * lh.1) (signed c.p (q.coeffOf x) * lh.2) ≤
          signed c.p (q.coeffOf x) * ((v x).val : Int) ∧
        signed c.p (q.coeffOf x) * ((v x).val : Int) ≤
          max (signed c.p (q.coeffOf x) * lh.1) (signed c.p (q.coeffOf x) * lh.2) := by
      intro x hx
      obtain ⟨⟨l, h'⟩, hlk⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall x hx)
      obtain ⟨φ, hφ, hφx⟩ := List.mem_filterMap.mp (lookup_mem hlk)
      obtain ⟨t, rfl, ht⟩ := rangeOfVar_some hφx
      have hφh := (allHold_iff v).mp hp _ hφ
      simp only [Fact.Holds, rep_of_asVar v ht] at hφh
      simp only [hlk, Option.getD_some]
      exact mul_mem_bounds hφh.1 hφh.2
    rw [hf]
    simp only [Fact.Holds, intervalBounds, Poly.intVal]
    have h1 := List.sum_le_sum fun x hx => (key x hx).1
    have h2 := List.sum_le_sum fun x hx => (key x hx).2
    constructor <;> omega
  · cases h

def intervalRule : LocalRule where
  name := "Interval"
  check := checkInterval
  sound c e prem _ h v _ hp := checkInterval_sound c e prem h v hp

/-! ## The group of a onehot fact, and e ≡ r + Σ wᵢ·xᵢ

IntervalGroup and IntBoundGroup check the same side condition: data "w" gives one signed
weight per member of the onehot fact, the members are distinct and not in r, e and r are
affine, and e ≡ r + Σ wᵢ·xᵢ. Then N(e) = N(r) + wₖ, for the member xₖ that is 1. -/

namespace Integer

/-- The side condition e ≡ r + Σ wᵢ·xᵢ of IntervalGroup and IntBoundGroup. -/
def checkGroup (p : Nat) (rule : String) (q r : Poly) (xs : List Nat) (ws : List Int) :
    Except String Unit := do
  need (ws.length == xs.length) s!"{rule}: data \"w\" does not give one weight per member"
  need (ws.all (isSigned p)) s!"{rule}: a weight of data \"w\" is not a signed value"
  need (decide xs.Nodup) s!"{rule}: the onehot fact lists a member twice"
  need (xs.all fun x => decide (x ∉ Poly.vars r)) s!"{rule}: a member of the group is in r"
  need (q.isAffine && r.isAffine) s!"{rule}: e or r is not affine"
  need (Poly.equiv p q (r ++ weighted ws xs)) s!"{rule}: e is not r + Σ wᵢ·xᵢ"

/-- Where onehot(x₁, …, xₘ) holds and xₖ is the member that is 1, N(e) = N(r) + wₖ. -/
theorem checkGroup_sound {c : Cert} (hwf : c.Wf) {rule : String} {q r : Poly} {xs : List Nat}
    {ws : List Int} (h : checkGroup c.p rule q r xs ws = .ok ()) (v : Nat → ZMod c.p) {k : Nat}
    (hall : ∀ (j : Nat) (h : j < xs.length), v xs[j] = if j = k then 1 else 0) :
    ws.length = xs.length ∧ q.intVal v = r.intVal v + ws.getD k 0 := by
  haveI := hwf.neZero
  haveI := hwf.one_lt
  unfold checkGroup at h
  obtain ⟨hlen, h⟩ := need_bind h
  obtain ⟨hws, h⟩ := need_bind h
  obtain ⟨hnd, h⟩ := need_bind h
  obtain ⟨hdis, h⟩ := need_bind h
  obtain ⟨haff, h⟩ := need_bind h
  have heq := need_ok h
  simp only [beq_iff_eq, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hlen hws hnd hdis haff
  refine ⟨hlen, ?_⟩
  rw [intVal_add haff.1 haff.2 hnd hdis hws
    (fun u => by rw [← Poly.eval_append]; exact Poly.equiv_sound u heq) v]
  rw [zipWith_sum_onehot v (fun z : ZMod c.p => (z.val : Int)) (by simp) (by simp [ZMod.val_one])
    ws xs k hlen hall]

end Integer

/-! ## IntervalGroup: L ≤ N(r) ≤ H and onehot(x₁, …, xₘ) give
L + min wᵢ ≤ N(e) ≤ H + max wᵢ, for e ≡ r + Σ wᵢ·xᵢ (data "w") -/

def checkIntervalGroup (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.irange r L H, .onehot xs], .irange q L' H' => do
    let ws ← Data.ints e "w"
    checkGroup c.p "IntervalGroup" q r xs ws
    need (ws.min? == some (L' - L) && ws.max? == some (H' - H))
      s!"IntervalGroup: the conclusion's bounds are not {L} + min w and {H} + max w"
  | _, _ => .error "IntervalGroup reads L ≤ N(r) ≤ H, then onehot(x₁, …, xₘ), and concludes an integer range"

theorem checkIntervalGroup_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkIntervalGroup c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkIntervalGroup at h
  split at h
  · rename_i r L H xs q L' H' hf
    obtain ⟨ws, -, h⟩ := bind_ok h
    obtain ⟨⟨⟩, hg, h⟩ := bind_ok h
    have hb := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq, List.min?_eq_some_iff, List.max?_eq_some_iff] at hb
    obtain ⟨⟨-, hmin⟩, ⟨-, hmax⟩⟩ := hb
    simp only [AllHold, and_true] at hp
    obtain ⟨hr, k, hk, hall⟩ := hp
    simp only [Fact.Holds] at hr
    obtain ⟨hlen, hsum⟩ := checkGroup_sound hwf hg v hall
    have hmem : ws.getD k 0 ∈ ws := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    have := hmin _ hmem
    have := hmax _ hmem
    rw [hf]; simp only [Fact.Holds]; omega
  · cases h

def intervalGroupRule : LocalRule where
  name := "IntervalGroup"
  check := checkIntervalGroup
  sound c e prem hwf h v _ hp := checkIntervalGroup_sound c e prem hwf h v hp

/-! ## ExactZero: e = 0 and L ≤ N(e) ≤ H give N(e) = 0, for −p < L and H < p -/

def checkExactZero (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.eq0 t, .irange q L H], .irange q' L' H' => do
    need (decide (q' = q) && L' == 0 && H' == 0)
      "ExactZero: the conclusion is not N(e) = 0 for the integer range's e"
    need q.isAffine "ExactZero: the integer range's polynomial is not affine"
    need (Poly.equiv c.p (t.toPoly c.p) q)
      "ExactZero: the equation's polynomial is not the integer range's"
    need (-(c.p : Int) < L && H < c.p) s!"ExactZero: the window [{L}, {H}] is not inside (-p, p)"
  | _, _ => .error "ExactZero reads e = 0, then L ≤ N(e) ≤ H, and concludes N(e) = 0"

theorem checkExactZero_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkExactZero c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  unfold checkExactZero at h
  split at h
  · rename_i t q L H q' L' H' hf
    obtain ⟨hc, h⟩ := need_bind h
    obtain ⟨ha, h⟩ := need_bind h
    obtain ⟨heq, h⟩ := need_bind h
    have hw := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc hw
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
    simp only [AllHold, Fact.Holds, and_true] at hp
    obtain ⟨ht, hL, hH⟩ := hp
    have hcast : ((q'.intVal v : Int) : ZMod c.p) = 0 := by
      rw [Poly.intVal_cast v ha, ← Poly.equiv_sound v heq, Term.eval_toPoly, ht]
    have := int_eq_zero_of_cast hcast (by omega) (by omega)
    rw [hf]; simp [Fact.Holds, this]
  · cases h

def exactZeroRule : LocalRule where
  name := "ExactZero"
  check := checkExactZero
  sound c e prem hwf h v _ hp := checkExactZero_sound c e prem hwf h v hp

/-! ## Reduce: L ≤ N(e) ≤ H gives L ≤ e ≤ H, for 0 ≤ L and H < p -/

def checkReduce (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.irange q L H], .range t lo hi => do
    need q.isAffine "Reduce: the integer range's polynomial is not affine"
    need (Poly.equiv c.p (t.toPoly c.p) q)
      "Reduce: the conclusion's polynomial is not the integer range's"
    need (lo == L && hi == H) s!"Reduce: the conclusion's bounds are not the premise's [{L}, {H}]"
    need (0 ≤ L && H < c.p) s!"Reduce: the window [{L}, {H}] is not inside [0, p)"
  | _, _ => .error "Reduce reads one integer range L ≤ N(e) ≤ H and concludes L ≤ e ≤ H"

theorem checkReduce_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkReduce c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  unfold checkReduce at h
  split at h
  · rename_i q L H t lo hi hf
    obtain ⟨ha, h⟩ := need_bind h
    obtain ⟨heq, h⟩ := need_bind h
    obtain ⟨hb, h⟩ := need_bind h
    have hw := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb hw
    obtain ⟨rfl, rfl⟩ := hb
    simp only [AllHold, Fact.Holds, and_true] at hp
    have hval : t.eval v = ((q.intVal v : Int) : ZMod c.p) := by
      rw [Poly.intVal_cast v ha, ← Term.eval_toPoly (p := c.p)]
      exact Poly.equiv_sound v heq
    have := (Term.rep_eq_iff v (t := t) (by omega) (by omega)).mpr hval
    rw [hf]; simp only [Fact.Holds, this]; exact hp
  · cases h

def reduceRule : LocalRule where
  name := "Reduce"
  check := checkReduce
  sound c e prem hwf h v _ hp := checkReduce_sound c e prem hwf h v hp

/-! ## NonzeroInterval: L ≤ N(G) ≤ H gives G ≠ 0, for j·p < L and H < (j + 1)·p (data "j") -/

def checkNonzeroInterval (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.irange q L H], .ne0 t => do
    let j ← Data.int e "j"
    need q.isAffine "NonzeroInterval: the integer range's polynomial is not affine"
    need (Poly.equiv c.p (t.toPoly c.p) q)
      "NonzeroInterval: the conclusion's polynomial is not the integer range's"
    need (j * c.p < L && H < (j + 1) * c.p)
      s!"NonzeroInterval: the window [{L}, {H}] is not inside ({j}·p, {j + 1}·p)"
  | _, _ => .error "NonzeroInterval reads one integer range L ≤ N(G) ≤ H and concludes G ≠ 0"

theorem checkNonzeroInterval_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkNonzeroInterval c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  unfold checkNonzeroInterval at h
  split at h
  · rename_i q L H t hf
    obtain ⟨j, -, h⟩ := bind_ok h
    obtain ⟨ha, h⟩ := need_bind h
    obtain ⟨heq, h⟩ := need_bind h
    have hw := need_ok h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨hjL, hHj⟩ := hw
    simp only [AllHold, Fact.Holds, and_true] at hp
    obtain ⟨hL, hH⟩ := hp
    rw [hf]
    simp only [Fact.Holds]
    intro h0
    have hcast : ((q.intVal v : Int) : ZMod c.p) = 0 := by
      rw [Poly.intVal_cast v ha, ← Poly.equiv_sound v heq, Term.eval_toPoly, h0]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    have hp0 : (0 : Int) < c.p := by have := hwf.two_lt; omega
    have h1 : (c.p : Int) * j < c.p * m := by rw [← hm, mul_comm]; exact lt_of_lt_of_le hjL hL
    have h2 : (c.p : Int) * m < c.p * (j + 1) := by
      rw [← hm, mul_comm (c.p : Int)]; exact lt_of_le_of_lt hH hHj
    have := lt_of_mul_lt_mul_left h1 hp0.le
    have := lt_of_mul_lt_mul_left h2 hp0.le
    omega
  · cases h

def nonzeroIntervalRule : LocalRule where
  name := "NonzeroInterval"
  check := checkNonzeroInterval
  sound c e prem hwf h v _ hp := checkNonzeroInterval_sound c e prem hwf h v hp

/-! ## IntBound: N(e) = 0 and L ≤ N(r) ≤ H give
max(0, ⌈−H/w⌉) ≤ x ≤ min(p − 1, ⌊−L/w⌋), for e ≡ w·x + r, x ∉ vars(r), w > 0
(data "x" and "w") -/

def checkIntBound (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.irange q L0 H0, .irange r L H], .range t lo hi => do
    let x ← Data.var c e "x"
    let w ← Data.int e "w"
    need (L0 == 0 && H0 == 0) "IntBound: the first premise is not N(e) = 0"
    need (0 < w && isSigned c.p w) s!"IntBound: w = {w} is not a positive signed value"
    need (decide (x ∉ Poly.vars r)) "IntBound: x is in r"
    need (q.isAffine && r.isAffine) "IntBound: e or r is not affine"
    need (Poly.equiv c.p q (r ++ weighted [w] [x])) "IntBound: e is not w·x + r"
    need (decide (t.asVar? c.p = some x)) "IntBound: the conclusion is not a range of x"
    let lo' := max 0 (-(H / w))
    let hi' := min ((c.p : Int) - 1) ((-L) / w)
    need (lo == lo' && hi == hi')
      s!"IntBound: the conclusion's bounds are not [{lo'}, {hi'}]"
  | _, _ => .error "IntBound reads N(e) = 0, then L ≤ N(r) ≤ H, and concludes a range of x"

theorem checkIntBound_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkIntBound c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  unfold checkIntBound at h
  split at h
  · rename_i q L0 H0 r L H t lo hi hf
    obtain ⟨x, -, h⟩ := bind_ok h
    obtain ⟨w, -, h⟩ := bind_ok h
    obtain ⟨h0, h⟩ := need_bind h
    obtain ⟨hw, h⟩ := need_bind h
    obtain ⟨hx, h⟩ := need_bind h
    obtain ⟨haff, h⟩ := need_bind h
    obtain ⟨heq, h⟩ := need_bind h
    obtain ⟨ht, h⟩ := need_bind h
    have hb := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0 hw hx haff ht hb
    obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨rfl, rfl⟩ := hb
    simp only [AllHold, Fact.Holds, and_true] at hp
    obtain ⟨⟨hq0, hq0'⟩, hL, hH⟩ := hp
    have hsum := intVal_add haff.1 haff.2 (List.nodup_singleton x)
      (fun y hy => by rw [List.mem_singleton.mp hy]; exact hx)
      (fun w' hw' => by rw [List.mem_singleton.mp hw']; exact hw.2)
      (fun u => by rw [← Poly.eval_append]; exact Poly.equiv_sound u heq) v
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
      add_zero] at hsum
    -- w·⟦x⟧ = −N(r) lies in [−H, −L].
    set X : Int := ((v x).val : Int) with hX
    have hX0 : 0 ≤ X := by omega
    have hXp : X < c.p := by have := ZMod.val_lt (v x); omega
    have hwX : w * X = -(r.intVal v) := by omega
    rw [hf]
    simp only [Fact.Holds, rep_of_asVar v ht]
    rw [← hX]
    constructor
    · refine max_le hX0 ?_
      have : -X ≤ H / w := (Int.le_ediv_iff_mul_le hw.1).mpr (by
        have : -X * w = -(w * X) := by ring
        omega)
      omega
    · refine le_min (by omega) ((Int.le_ediv_iff_mul_le hw.1).mpr ?_)
      have : X * w = w * X := by ring
      omega
  · cases h

def intBoundRule : LocalRule where
  name := "IntBound"
  check := checkIntBound
  sound c e prem hwf h v _ hp := checkIntBound_sound c e prem hwf h v hp

/-! ## IntBoundGroup: N(e) = 0, L ≤ N(r) ≤ H and onehot(x₁, …, xₘ) give xᵢ ∈ {0}, for
e ≡ r + Σ wⱼ·xⱼ (data "w") and −wᵢ ∉ [L, H] -/

def checkIntBoundGroup (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.irange q L0 H0, .irange r L H, .onehot xs], .set t D => do
    let ws ← Data.ints e "w"
    need (L0 == 0 && H0 == 0) "IntBoundGroup: the first premise is not N(e) = 0"
    checkGroup c.p "IntBoundGroup" q r xs ws
    need (decide (D = [0])) "IntBoundGroup concludes xᵢ ∈ {0}"
    let y ← ofOption (t.asVar? c.p) "IntBoundGroup: the conclusion is not about a variable"
    need ((xs.zip ws).any fun (x, w) => x == y && !(decide (L ≤ -w) && decide (-w ≤ H)))
      s!"IntBoundGroup: the conclusion's variable is no member whose -w lies outside [{L}, {H}]"
  | _, _ =>
    .error "IntBoundGroup reads N(e) = 0, then L ≤ N(r) ≤ H, then onehot(x₁, …, xₘ), and concludes xᵢ ∈ {0}"

theorem checkIntBoundGroup_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkIntBoundGroup c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  unfold checkIntBoundGroup at h
  split at h
  · rename_i q L0 H0 r L H xs t D hf
    obtain ⟨ws, -, h⟩ := bind_ok h
    obtain ⟨h0, h⟩ := need_bind h
    obtain ⟨⟨⟩, hg, h⟩ := bind_ok h
    obtain ⟨hD, h⟩ := need_bind h
    obtain ⟨y, hy, h⟩ := bind_ok h
    have hy := ofOption_ok hy
    have hany := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0 hD
    obtain ⟨rfl, rfl⟩ := h0
    subst hD
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, Prod.exists] at hany
    obtain ⟨x, w, hxw, rfl, hout⟩ := hany
    simp only [AllHold, and_true] at hp
    obtain ⟨hq, hr, k, hk, hall⟩ := hp
    simp only [Fact.Holds] at hq hr
    obtain ⟨hlen, hsum⟩ := checkGroup_sound hwf hg v hall
    -- The member that is 1 has −wₖ = N(r) in [L, H]; the conclusion's has −wᵢ outside.
    obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hxw
    rw [List.getElem_zip] at hzi
    simp only [List.length_zip] at hi
    obtain ⟨hxi, hwi⟩ := Prod.mk.inj hzi
    have hik : i ≠ k := by
      rintro rfl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), hwi,
        Option.getD_some] at hsum
      omega
    have hv : v xs[i] = 0 := by rw [hall i (by omega), if_neg hik]
    rw [hf]
    simp only [Fact.Holds, rep_of_asVar v hy, ← hxi, hv, ZMod.val_zero, Nat.cast_zero,
      List.mem_singleton]
  · cases h

def intBoundGroupRule : LocalRule where
  name := "IntBoundGroup"
  check := checkIntBoundGroup
  sound c e prem hwf h v _ hp := checkIntBoundGroup_sound c e prem hwf h v hp

/-! ## NoWrap: G·e = 0, lᵢ ≤ aᵢ ≤ hᵢ (each i) and Aₖ ≤ N(Lₖ) ≤ Bₖ (each k) give G·T = 0,
for e ≡ Σ cᵢ·aᵢ + Σ dₖ·Lₖ², each cᵢ and dₖ in (0, p), each Lₖ affine,
Σ cᵢ·hᵢ + Σ dₖ·max(Aₖ², Bₖ²) < p, and T an aᵢ or an Lₖ (data "c", "d", "G", "T", "bound")

The proof reads each term of the sum as a nonnegative integer: cᵢ·⟦aᵢ⟧, or dₖ·N(Lₖ)². Their
sum is congruent to e and lies in [0, p), so where e = 0 it is 0, and so is every term. -/

namespace Integer

/-- A term of NoWrap's sum: cᵢ·aᵢ, from a range with upper bound hᵢ, or dₖ·Lₖ², from an
integer range [Aₖ, Bₖ]. -/
inductive NoWrapKind where
  | range (hi : Int)
  | irange (A B : Int)

/-- A term of NoWrap's sum: its weight w (cᵢ or dₖ), its polynomial q (aᵢ or Lₖ), and its
kind. -/
structure NoWrapTerm where
  w : Int
  q : Poly
  kind : NoWrapKind

/-- The term's polynomial: w·q, or w·q². -/
def NoWrapTerm.poly (p : Nat) (s : NoWrapTerm) : Poly :=
  match s.kind with
  | .range _ => Poly.scale s.w s.q
  | .irange .. => Poly.scale s.w (Poly.mul p s.q s.q)

/-- The term's bound: w·hᵢ, or w·max(Aₖ², Bₖ²). -/
def NoWrapTerm.bound (s : NoWrapTerm) : Int :=
  match s.kind with
  | .range hi => s.w * hi
  | .irange A B => s.w * max (A * A) (B * B)

/-- The term's weight lies in (0, p), and an Lₖ is affine. -/
def NoWrapTerm.ok (p : Nat) (s : NoWrapTerm) : Bool :=
  decide (0 < s.w) && decide (s.w < p) &&
    match s.kind with
    | .range _ => true
    | .irange .. => s.q.isAffine

/-- The integer the term stands for: w·⟦q⟧, or w·N(q)². -/
def NoWrapTerm.val {p : Nat} (v : Nat → ZMod p) (s : NoWrapTerm) : Int :=
  match s.kind with
  | .range _ => s.w * ((Poly.eval v s.q).val : Int)
  | .irange .. => s.w * (s.q.intVal v * s.q.intVal v)

/-- What the term's premise says of it. -/
def NoWrapTerm.Holds {p : Nat} (v : Nat → ZMod p) (s : NoWrapTerm) : Prop :=
  match s.kind with
  | .range hi => ((Poly.eval v s.q).val : Int) ≤ hi
  | .irange A B => A ≤ s.q.intVal v ∧ s.q.intVal v ≤ B

/-- The terms of NoWrap's sum: one per range premise, with the weights cs, then one per
integer range premise, with the weights ds. -/
def noWrapTerms (p : Nat) : List Int → List Int → List Fact → Option (List NoWrapTerm)
  | c :: cs, ds, .range a _ hi :: φs =>
    (noWrapTerms p cs ds φs).map (⟨c, a.toPoly p, .range hi⟩ :: ·)
  | [], d :: ds, .irange L A B :: φs =>
    (noWrapTerms p [] ds φs).map (⟨d, L, .irange A B⟩ :: ·)
  | [], [], [] => some []
  | _, _, _ => none

theorem noWrapTerms_holds {p : Nat} (v : Nat → ZMod p) (cs ds : List Int) (φs : List Fact) :
    ∀ {ts : List NoWrapTerm}, noWrapTerms p cs ds φs = some ts → AllHold v φs →
      ∀ s ∈ ts, s.Holds v := by
  fun_induction noWrapTerms p cs ds φs with
  | case1 c cs ds a lo hi φs ih =>
    intro ts h hp s hs
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨ts', h', rfl⟩ := h
    simp only [AllHold] at hp
    rcases List.mem_cons.mp hs with rfl | hs
    · simp only [NoWrapTerm.Holds, Term.eval_toPoly]
      exact hp.1.2
    · exact ih h' hp.2 s hs
  | case2 d ds L A B φs ih =>
    intro ts h hp s hs
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨ts', h', rfl⟩ := h
    simp only [AllHold] at hp
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hp.1
    · exact ih h' hp.2 s hs
  | case3 => intro ts h _ s hs; cases h; cases hs
  | case4 => intro ts h; cases h

theorem eval_flatten {p : Nat} (v : Nat → ZMod p) (f : NoWrapTerm → Poly) :
    ∀ ts : List NoWrapTerm,
      Poly.eval v (ts.map f).flatten = (ts.map fun s => Poly.eval v (f s)).sum
  | [] => by simp
  | s :: ts => by simp [List.flatten_cons, Poly.eval_append, eval_flatten v f ts]

theorem cast_sum {p : Nat} (f : NoWrapTerm → Int) : ∀ ts : List NoWrapTerm,
    (((ts.map f).sum : Int) : ZMod p) = (ts.map fun s => (f s : ZMod p)).sum
  | [] => by simp
  | s :: ts => by simp [cast_sum f ts]

/-- What NoWrap's proof reads from one term: it is a nonnegative integer at most its bound,
congruent to its polynomial, and 0 only where q = 0. -/
theorem NoWrapTerm.facts {p : Nat} [NeZero p] (v : Nat → ZMod p) (s : NoWrapTerm)
    (hok : s.ok p = true) (hh : s.Holds v) :
    0 ≤ s.val v ∧ s.val v ≤ s.bound ∧ ((s.val v : Int) : ZMod p) = Poly.eval v (s.poly p) ∧
      (s.val v = 0 → Poly.eval v s.q = 0) := by
  obtain ⟨w, q, kind⟩ := s
  cases kind with
  | range hi =>
    simp only [NoWrapTerm.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true] at hok
    obtain ⟨hw, -⟩ := hok
    simp only [NoWrapTerm.val, NoWrapTerm.bound, NoWrapTerm.poly, NoWrapTerm.Holds] at hh ⊢
    refine ⟨Int.mul_nonneg hw.le (by omega), mul_le_mul_of_nonneg_left hh hw.le, ?_, fun h0 => ?_⟩
    · simp
    · rcases Int.mul_eq_zero.mp h0 with h | h
      · omega
      · exact (ZMod.val_eq_zero _).mp (by omega)
  | irange A B =>
    simp only [NoWrapTerm.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hw, -⟩, ha⟩ := hok
    simp only [NoWrapTerm.val, NoWrapTerm.bound, NoWrapTerm.poly, NoWrapTerm.Holds] at hh ⊢
    set N := q.intVal v with hN
    have hsq : N * N ≤ max (A * A) (B * B) := by
      rcases le_total 0 N with h0 | h0
      · exact le_trans (mul_self_le_mul_self h0 hh.2) (le_max_right _ _)
      · have := mul_self_le_mul_self (a := -N) (b := -A) (by omega) (by omega)
        rw [neg_mul_neg, neg_mul_neg] at this
        exact le_trans this (le_max_left _ _)
    refine ⟨Int.mul_nonneg hw.le (mul_self_nonneg N), mul_le_mul_of_nonneg_left hsq hw.le, ?_,
      fun h0 => ?_⟩
    · rw [Poly.eval_scale, Poly.eval_mul, ← Poly.intVal_cast v ha, ← hN]
      push_cast; ring
    · rcases Int.mul_eq_zero.mp h0 with h | h
      · omega
      · rw [← Poly.intVal_cast v ha, ← hN, mul_self_eq_zero.mp h, Int.cast_zero]

/-- Where Σ w·q (and w·q²) = 0 and the bounds sum below p, every q = 0. -/
theorem noWrap_zero {p : Nat} [NeZero p] (v : Nat → ZMod p) (ts : List NoWrapTerm)
    (hok : ∀ s ∈ ts, s.ok p = true) (hh : ∀ s ∈ ts, s.Holds v)
    (hb : (ts.map NoWrapTerm.bound).sum < p)
    (h0 : Poly.eval v (ts.map (NoWrapTerm.poly p)).flatten = 0) :
    ∀ s ∈ ts, Poly.eval v s.q = 0 := by
  have hf := fun s (hs : s ∈ ts) => NoWrapTerm.facts v s (hok s hs) (hh s hs)
  -- I = Σ val: congruent to the sum's polynomial, so to 0, and in [0, p).
  have hnn : ∀ x ∈ ts.map (NoWrapTerm.val v), 0 ≤ x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact (hf s hs).1
  have hI0 := List.sum_nonneg hnn
  have hIb : (ts.map (NoWrapTerm.val v)).sum ≤ (ts.map NoWrapTerm.bound).sum :=
    List.sum_le_sum fun s hs => (hf s hs).2.1
  have hcast : (((ts.map (NoWrapTerm.val v)).sum : Int) : ZMod p) = 0 := by
    rw [cast_sum, ← h0, eval_flatten]
    congr 1
    exact List.map_congr_left fun s hs => (hf s hs).2.2.1
  have hI := int_eq_zero_of_cast hcast (by omega) (by omega)
  intro s hs
  have hle := List.single_le_sum hnn _ (List.mem_map_of_mem hs)
  exact (hf s hs).2.2.2 (by have := (hf s hs).1; omega)

end Integer

def checkNoWrap (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | .eq0 P :: φs, .eq0 Q => do
    let cs ← Data.ints e "c"
    let ds ← Data.ints e "d"
    let G ← Data.poly c e "G"
    let T ← Data.nat e "T"
    let bound ← Data.int e "bound"
    let ts ← ofOption (noWrapTerms c.p cs ds φs)
      "NoWrap: the premises are not G·e = 0, then a range per c, then an integer range per d"
    need (ts.all (NoWrapTerm.ok c.p)) "NoWrap: a c or d is not in (0, p), or an L_k is not affine"
    need (bound == (ts.map NoWrapTerm.bound).sum && bound < c.p)
      s!"NoWrap: Σ cᵢ·hᵢ + Σ dₖ·max(Aₖ², Bₖ²) is {(ts.map NoWrapTerm.bound).sum}, not data \"bound\" = {bound} below p"
    need (Poly.equiv c.p (P.toPoly c.p) (Poly.mul c.p G (ts.map (NoWrapTerm.poly c.p)).flatten))
      "NoWrap: the first premise's polynomial is not G·(Σ cᵢ·aᵢ + Σ dₖ·Lₖ²)"
    let s ← ofOption ts[T]? s!"NoWrap: T = {T} is the index of no aᵢ or Lₖ"
    need (Poly.equiv c.p (Q.toPoly c.p) (Poly.mul c.p G s.q))
      "NoWrap: the conclusion's polynomial is not G·T"
  | _, _ => .error "NoWrap reads G·e = 0, then ranges, then integer ranges, and concludes G·T = 0"

theorem checkNoWrap_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkNoWrap c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  haveI := hwf.fact
  unfold checkNoWrap at h
  split at h
  · rename_i P φs Q hf
    obtain ⟨cs, -, h⟩ := bind_ok h
    obtain ⟨ds, -, h⟩ := bind_ok h
    obtain ⟨G, -, h⟩ := bind_ok h
    obtain ⟨T, -, h⟩ := bind_ok h
    obtain ⟨bound, -, h⟩ := bind_ok h
    obtain ⟨ts, hts, h⟩ := bind_ok h
    obtain ⟨hok, h⟩ := need_bind h
    obtain ⟨hb, h⟩ := need_bind h
    obtain ⟨hP, h⟩ := need_bind h
    obtain ⟨s, hs, h⟩ := bind_ok h
    have hQ := need_ok h
    have hts := ofOption_ok hts
    have hs := ofOption_ok hs
    simp only [List.all_eq_true] at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    simp only [AllHold] at hp
    obtain ⟨hP0, hφs⟩ := hp
    simp only [Fact.Holds] at hP0
    have hPe := Poly.equiv_sound v hP
    rw [Term.eval_toPoly, hP0, Poly.eval_mul] at hPe
    have hQe := Poly.equiv_sound v hQ
    rw [Term.eval_toPoly, Poly.eval_mul] at hQe
    rw [hf]
    simp only [Fact.Holds]
    rw [hQe]
    rcases mul_eq_zero.mp hPe.symm with hG | hE
    · rw [hG, zero_mul]
    · rw [noWrap_zero v ts hok (noWrapTerms_holds v cs ds φs hts hφs) (by omega) hE s
        (List.mem_of_getElem? hs), mul_zero]
  · cases h

def noWrapRule : LocalRule where
  name := "NoWrap"
  check := checkNoWrap
  sound c e prem hwf h v _ hp := checkNoWrap_sound c e prem hwf h v hp

/-! ## OneHotSum: x₁ + ⋯ + xₙ − 1 = 0 and 0 ≤ xᵢ ≤ 1 (each i) give onehot(x₁, …, xₙ),
for n < p -/

namespace Integer

/-- The premises are 0 ≤ xᵢ ≤ 1 for each member xᵢ, in order. -/
def unitRanges (p : Nat) : List Nat → List Fact → Bool
  | [], [] => true
  | x :: xs, .range t lo hi :: φs =>
    decide (t.asVar? p = some x) && lo == 0 && hi == 1 && unitRanges p xs φs
  | _, _ => false

theorem unitRanges_sound {p : Nat} (v : Nat → ZMod p) :
    ∀ {xs : List Nat} {φs : List Fact}, unitRanges p xs φs = true → AllHold v φs →
      ∀ x ∈ xs, (v x).val ≤ 1
  | [], [], _, _ => by simp
  | x :: xs, .range t lo hi :: φs, h, hp => by
    simp only [unitRanges, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨ht, -⟩, rfl⟩, h⟩ := h
    simp only [AllHold, Fact.Holds, rep_of_asVar v ht] at hp
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact unitRanges_sound v h hp.2 y hy
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [unitRanges] at h
  | _ :: _, .eq0 _ :: _, h, _ | _ :: _, .ne0 _ :: _, h, _ | _ :: _, .set .. :: _, h, _
  | _ :: _, .irange .. :: _, h, _ | _ :: _, .onehot _ :: _, h, _
  | _ :: _, .gated .. :: _, h, _ | _ :: _, .anyof _ :: _, h, _ | _ :: _, .bottom :: _, h, _
  | _ :: _, .case .. :: _, h, _ => by simp [unitRanges] at h

/-- Members whose values are 0 or 1 and whose ⟦xᵢ⟧ sum to 1: exactly one of them is 1. -/
theorem onehot_of_sum_one {p : Nat} [_root_.Fact (1 < p)] (v : Nat → ZMod p) :
    ∀ (xs : List Nat), (∀ x ∈ xs, (v x).val ≤ 1) → (xs.map fun x => (v x).val).sum = 1 →
      (Fact.onehot xs).Holds v
  | [], _, h => by simp at h
  | x :: xs, hb, h => by
    have : NeZero p := ⟨by have := (‹_root_.Fact (1 < p)›).out; omega⟩
    simp only [List.map_cons, List.sum_cons] at h
    have hx := hb x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, (v y).val ≤ 1 := fun y hy => hb y (List.mem_cons_of_mem _ hy)
    rcases Nat.lt_or_ge (v x).val 1 with h0 | h1
    · -- x is 0, and one of the rest is 1.
      have hv0 : v x = 0 := (ZMod.val_eq_zero _).mp (by omega)
      obtain ⟨i, hi, hall⟩ := onehot_of_sum_one v xs hxs (by omega)
      refine ⟨i + 1, by simp; omega, fun j hj => ?_⟩
      cases j with
      | zero => simp [hv0]
      | succ j =>
        rw [List.getElem_cons_succ, hall j (by simp at hj; omega)]
        simp
    · -- x is 1, and the rest are 0.
      have hv1 : v x = 1 := by
        rw [← ZMod.natCast_zmod_val (v x), show (v x).val = 1 by omega, Nat.cast_one]
      have hrest : ∀ y ∈ xs, v y = 0 := by
        intro y hy
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => (v x).val) hy)
        simp only at this
        exact (ZMod.val_eq_zero _).mp (by omega)
      refine ⟨0, by simp, fun j hj => ?_⟩
      cases j with
      | zero => simp [hv1]
      | succ j => simp [hrest _ (List.getElem_mem _)]

/-- Σ ⟦xᵢ⟧, cast to F_p, is the value of the polynomial x₁ + ⋯ + xₙ. -/
theorem cast_sum_val {p : Nat} [NeZero p] (v : Nat → ZMod p) : ∀ xs : List Nat,
    (((xs.map fun x => (v x).val).sum : Nat) : ZMod p) = Poly.eval v (xs.map Poly.var).flatten
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, Poly.eval_append, Poly.eval_var,
      Nat.cast_add, ZMod.natCast_zmod_val, cast_sum_val v xs]

end Integer

def checkOneHotSum (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | .eq0 t :: φs, .onehot xs => do
    need (decide (xs.length < c.p)) "OneHotSum: the onehot fact has p members or more"
    need (Poly.equiv c.p (t.toPoly c.p) ((xs.map Poly.var).flatten ++ [(-1, [])]))
      "OneHotSum: the first premise's polynomial is not the members' sum minus 1"
    need (unitRanges c.p xs φs)
      "OneHotSum: the premises after the first are not 0 ≤ xᵢ ≤ 1 for each member, in order"
  | _, _ =>
    .error "OneHotSum reads x₁ + ⋯ + xₙ − 1 = 0, then 0 ≤ xᵢ ≤ 1 for each i, and concludes onehot(x₁, …, xₙ)"

theorem checkOneHotSum_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkOneHotSum c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  haveI := hwf.one_lt
  unfold checkOneHotSum at h
  split at h
  · rename_i t φs xs hf
    obtain ⟨hn, h⟩ := need_bind h
    obtain ⟨heq, h⟩ := need_bind h
    have hu := need_ok h
    simp only [decide_eq_true_eq] at hn
    simp only [AllHold] at hp
    obtain ⟨ht, hφs⟩ := hp
    simp only [Fact.Holds] at ht
    have hb := unitRanges_sound v hu hφs
    -- The integer sum S of the ⟦xᵢ⟧ lies in [0, n] ⊆ [0, p) and is congruent to 1.
    have hsum : Poly.eval v (xs.map Poly.var).flatten = 1 := by
      have := Poly.equiv_sound v heq
      rw [Term.eval_toPoly, ht, Poly.eval_append] at this
      simp only [Poly.eval_cons, Poly.eval_nil, Mono.eval_nil, Int.cast_neg, Int.cast_one,
        mul_one, add_zero] at this
      linear_combination -this
    have hS : (((xs.map fun x => (v x).val).sum : Nat) : ZMod c.p) = 1 := by
      rw [← hsum, cast_sum_val]
    have hle : (xs.map fun x => (v x).val).sum ≤ xs.length := by
      have := List.sum_le_sum (l := xs) (f := fun x => (v x).val) (g := fun _ => 1) hb
      simpa using this
    have hS1 : (xs.map fun x => (v x).val).sum = 1 := by
      have := congrArg ZMod.val hS
      rw [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    rw [hf]
    exact onehot_of_sum_one v xs hb hS1
  · cases h

def oneHotSumRule : LocalRule where
  name := "OneHotSum"
  check := checkOneHotSum
  sound c e prem hwf h v _ hp := checkOneHotSum_sound c e prem hwf h v hp

/-- The rules of this file. -/
def integerRules : List Rule :=
  [intervalRule.toRule, intervalGroupRule.toRule, exactZeroRule.toRule, reduceRule.toRule,
   nonzeroIntervalRule.toRule, intBoundRule.toRule, intBoundGroupRule.toRule, noWrapRule.toRule,
   oneHotSumRule.toRule]

end Certificates
