/-
A3's rules, on ranges and finite sets, and A2's SumSplit. Their data, as certificate.py's
docstring gives it:
- FullRange, Weaken, Hull, Enumerate, Meet, MeetSet, Filter, Pin: none. Weaken's premise
  and conclusion have polynomials that are equal once expanded.
- Invert: "a" and "b", the premise being a·y + b ∈ D.
- ExcludeRoot, ExcludeLow, ExcludeHigh: none. The first premise's polynomial is x − v.
- OpenGate: none. The gated premise's g is the second premise's polynomial, and the
  conclusion is its range of e.
- SumSplit: none. The conclusion's polynomial is the sum of the premises'.

Each rule is a `LocalRule` (Rule.lean), added to `rangeRules` as `r.toRule`. A helper only
these rules use goes in the namespace `Certificates.Ranges`, so that its name meets no
other family's.

Two facts are about the same e when their polynomials are ≡ (`Term.equiv`), whether each is
expanded or written. A set is compared as a set (`sameSet`), except Enumerate's, which is
read in the order the emitter writes it, ascending.
-/
import Certificates.Rule
import Certificates.Facts
import Certificates.Data
import Certificates.Lemmas

namespace Certificates

namespace Ranges

/-! ## Checks as a sequence of conditions -/

/-- One condition of a check: `.ok ()` when b holds, else the error msg. -/
def need (b : Bool) (msg : String) : Except String Unit := if b then .ok () else .error msg

/-- A value the check needs: the value o holds, else the error msg. -/
def needSome {α : Type} (o : Option α) (msg : String) : Except String α :=
  match o with
  | some a => .ok a
  | none => .error msg

theorem need_eq_ok {b : Bool} {msg : String} {u : Unit} : need b msg = .ok u ↔ b = true := by
  cases b <;> simp [need]

theorem needSome_eq_ok {α : Type} {o : Option α} {msg : String} {a : α} :
    needSome o msg = .ok a ↔ o = some a := by
  cases o <;> simp [needSome]

theorem bind_eq_ok {α : Type} {x : Except String α} {f : α → Except String Unit} :
    (x >>= f) = .ok () ↔ ∃ a, x = .ok a ∧ f a = .ok () := by
  cases x <;> simp [bind, Except.bind]

theorem need_bind_eq_ok {b : Bool} {msg : String} {f : Unit → Except String Unit} :
    (need b msg >>= f) = .ok () ↔ b = true ∧ f () = .ok () := by
  cases b <;> simp [need, bind, Except.bind]

/-! ## Sets -/

/-- A member of the second set of `sameSet D D'` is in the first. -/
theorem mem_of_sameSet {D D' : List Int} (h : sameSet D D' = true) {x : Int} (hx : x ∈ D') :
    x ∈ D := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2 x hx

/-- D lists lo, lo + 1, …, hi, in that order: {lo, …, hi}, as the emitter writes it. -/
def isRun : Int → Int → List Int → Bool
  | lo, hi, [] => decide (hi < lo)
  | lo, hi, d :: ds => decide (d = lo ∧ lo ≤ hi) && isRun (lo + 1) hi ds

theorem mem_of_isRun : ∀ {lo hi : Int} {D : List Int}, isRun lo hi D = true →
    ∀ k, lo ≤ k → k ≤ hi → k ∈ D
  | lo, hi, [], h, k, h1, h2 => by
    simp only [isRun, decide_eq_true_eq] at h; omega
  | lo, hi, d :: ds, h, k, h1, h2 => by
    simp only [isRun, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, -⟩, h⟩ := h
    by_cases hk : k = d
    · simp [hk]
    · exact List.mem_cons_of_mem _ (mem_of_isRun h k (by omega) h2)

/-! ## Values -/

/-- A candidate for a⁻¹ mod p: a's Bézout coefficient against p. The check verifies that
a times it is 1 mod p, so nothing here is trusted. -/
def modInv (p : Nat) (a : Int) : Int := Nat.gcdA (a % (p : Int)).toNat p

/-- The sum of the premises' polynomials, if every premise is an equation. -/
def sumOfEqs (p : Nat) : List Fact → Option Poly
  | [] => some []
  | .eq0 t :: φs => (sumOfEqs p φs).map (t.toPoly p ++ ·)
  | _ :: _ => none

theorem sumOfEqs_eval {p : Nat} (v : Nat → ZMod p) :
    ∀ {φs : List Fact} {s : Poly}, sumOfEqs p φs = some s → AllHold v φs → Poly.eval v s = 0
  | [], s, h, _ => by simp only [sumOfEqs, Option.some.injEq] at h; subst h; rfl
  | .eq0 t :: φs, s, h, hp => by
    simp only [sumOfEqs, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', rfl⟩ := h
    simp only [AllHold, Fact.Holds] at hp
    rw [Poly.eval_append, Term.eval_toPoly, hp.1, sumOfEqs_eval v hs' hp.2, add_zero]
  | .ne0 _ :: _, _, h, _ | .range .. :: _, _, h, _ | .set .. :: _, _, h, _
  | .irange .. :: _, _, h, _ | .onehot _ :: _, _, h, _ | .gated .. :: _, _, h, _
  | .anyof _ :: _, _, h, _ | .bottom :: _, _, h, _ | .case .. :: _, _, h, _ => by
    simp [sumOfEqs] at h

/-- Two terms that are ≡ have the same ⟦e⟧. -/
theorem rep_of_equiv {p : Nat} (v : Nat → ZMod p) {a b : Term} (h : Term.equiv p a b = true) :
    b.rep v = a.rep v :=
  (Term.equiv_rep v h).symm

end Ranges

open Ranges

/-! ## FullRange: 0 ≤ e ≤ p − 1 -/

def checkFullRange (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [], .range _ lo hi =>
    need (decide (lo = 0 ∧ hi = (c.p : Int) - 1))
      s!"FullRange: the range is [{lo}, {hi}], not [0, p - 1]"
  | _, _ => .error "FullRange has no premises and concludes 0 ≤ e ≤ p - 1"

theorem checkFullRange_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkFullRange c e prem = .ok ()) (v : Nat → ZMod c.p) : e.fact.Holds v := by
  haveI := hwf.neZero
  unfold checkFullRange at h
  split at h
  next t lo hi hf =>
    simp only [need_eq_ok, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h0 := Term.rep_nonneg v t
    have h1 := Term.rep_lt v t
    rw [hf]; simp only [Fact.Holds]; omega
  next => cases h

def fullRangeRule : LocalRule where
  name := "FullRange"
  check := checkFullRange
  sound c e prem hwf h v _ _ := checkFullRange_sound c e prem hwf h v

/-! ## Weaken: lo ≤ e ≤ hi gives lo′ ≤ e ≤ hi′, for lo′ ≤ lo and hi ≤ hi′ -/

def checkWeaken (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.range t lo hi], .range t' lo' hi' => do
    need (Term.equiv c.p t t') "Weaken: the conclusion's polynomial is not the premise's"
    need (decide (lo' ≤ lo ∧ hi ≤ hi'))
      s!"Weaken: [{lo'}, {hi'}] does not contain the premise's [{lo}, {hi}]"
  | _, _ => .error "Weaken reads lo ≤ e ≤ hi and concludes lo' ≤ e ≤ hi'"

theorem checkWeaken_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkWeaken c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkWeaken at h
  split at h
  next t lo hi t' lo' hi' hf =>
    simp only [need_bind_eq_ok, need_eq_ok, decide_eq_true_eq] at h
    obtain ⟨he, h1, h2⟩ := h
    simp only [AllHold, Fact.Holds, and_true] at hp
    rw [hf]; simp only [Fact.Holds]
    rw [rep_of_equiv v he]; omega
  next => cases h

def weakenRule : LocalRule where
  name := "Weaken"
  check := checkWeaken
  sound c e prem _ h v _ hp := checkWeaken_sound c e prem h v hp

/-! ## Hull: e ∈ D, D ≠ ∅, gives min D ≤ e ≤ max D

lo and hi are min D and max D exactly when both are in D and every member of D lies
between them. -/

def checkHull (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.set t D], .range t' lo hi => do
    need (Term.equiv c.p t t') "Hull: the conclusion's polynomial is not the set's"
    need (decide (lo ∈ D ∧ hi ∈ D) && D.all fun d => decide (lo ≤ d ∧ d ≤ hi))
      s!"Hull: [{lo}, {hi}] is not [min D, max D] for the premise's set"
  | _, _ => .error "Hull reads e ∈ D and concludes min D ≤ e ≤ max D"

theorem checkHull_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkHull c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkHull at h
  split at h
  next t D t' lo hi hf =>
    simp only [need_bind_eq_ok, need_eq_ok, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    obtain ⟨he, -, hall⟩ := h
    simp only [AllHold, Fact.Holds, and_true] at hp
    rw [hf]; simp only [Fact.Holds]
    rw [rep_of_equiv v he]; exact hall _ hp
  next => cases h

def hullRule : LocalRule where
  name := "Hull"
  check := checkHull
  sound c e prem _ h v _ hp := checkHull_sound c e prem h v hp

/-! ## Enumerate: lo ≤ e ≤ hi gives e ∈ {lo, lo + 1, …, hi} -/

def checkEnumerate (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.range t lo hi], .set t' D => do
    need (Term.equiv c.p t t') "Enumerate: the conclusion's polynomial is not the range's"
    need (isRun lo hi D) s!"Enumerate: the set does not list {lo} to {hi}, ascending"
  | _, _ => .error "Enumerate reads lo ≤ e ≤ hi and concludes e ∈ {lo, ..., hi}"

theorem checkEnumerate_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkEnumerate c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkEnumerate at h
  split at h
  next t lo hi t' D hf =>
    simp only [need_bind_eq_ok, need_eq_ok] at h
    obtain ⟨he, hrun⟩ := h
    simp only [AllHold, Fact.Holds, and_true] at hp
    rw [hf]; simp only [Fact.Holds]
    rw [rep_of_equiv v he]; exact mem_of_isRun hrun _ hp.1 hp.2
  next => cases h

def enumerateRule : LocalRule where
  name := "Enumerate"
  check := checkEnumerate
  sound c e prem _ h v _ hp := checkEnumerate_sound c e prem h v hp

/-! ## Meet: lo ≤ e ≤ hi and lo′ ≤ e ≤ hi′ give max(lo, lo′) ≤ e ≤ min(hi, hi′) -/

def checkMeet (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.range t lo hi, .range t' lo' hi'], .range t'' lo'' hi'' => do
    need (Term.equiv c.p t t'' && Term.equiv c.p t' t'')
      "Meet: the premises' polynomials are not the conclusion's"
    need (decide (lo'' = max lo lo' ∧ hi'' = min hi hi'))
      s!"Meet: [{lo''}, {hi''}] is not the meet of [{lo}, {hi}] and [{lo'}, {hi'}]"
  | _, _ => .error "Meet reads two ranges of e and concludes their meet"

theorem checkMeet_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkMeet c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkMeet at h
  split at h
  next t lo hi t' lo' hi' t'' lo'' hi'' hf =>
    simp only [need_bind_eq_ok, need_eq_ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨he, he'⟩, rfl, rfl⟩ := h
    simp only [AllHold, Fact.Holds, and_true] at hp
    rw [hf]; simp only [Fact.Holds]
    rw [← rep_of_equiv v he] at hp
    rw [← rep_of_equiv v he'] at hp
    omega
  next => cases h

def meetRule : LocalRule where
  name := "Meet"
  check := checkMeet
  sound c e prem _ h v _ hp := checkMeet_sound c e prem h v hp

/-! ## MeetSet: e ∈ D and e ∈ D′ give e ∈ D ∩ D′ -/

def checkMeetSet (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.set t D, .set t' D'], .set t'' D'' => do
    need (Term.equiv c.p t t'' && Term.equiv c.p t' t'')
      "MeetSet: the premises' polynomials are not the conclusion's"
    need (sameSet D'' (D.filter (· ∈ D'))) "MeetSet: the set is not the premises' intersection"
  | _, _ => .error "MeetSet reads two sets of e and concludes their intersection"

theorem checkMeetSet_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkMeetSet c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkMeetSet at h
  split at h
  next t D t' D' t'' D'' hf =>
    simp only [need_bind_eq_ok, need_eq_ok, Bool.and_eq_true] at h
    obtain ⟨⟨he, he'⟩, hs⟩ := h
    simp only [AllHold, Fact.Holds, and_true] at hp
    rw [hf]; simp only [Fact.Holds]
    rw [← rep_of_equiv v he, ← rep_of_equiv v he'] at hp
    exact mem_of_sameSet hs (List.mem_filter.mpr ⟨hp.1, by simpa using hp.2⟩)
  next => cases h

def meetSetRule : LocalRule where
  name := "MeetSet"
  check := checkMeetSet
  sound c e prem _ h v _ hp := checkMeetSet_sound c e prem h v hp

/-! ## Filter: e ∈ D and lo ≤ e ≤ hi give e ∈ {v ∈ D : lo ≤ v ≤ hi} -/

def checkFilter (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.set t D, .range t' lo hi], .set t'' D'' => do
    need (Term.equiv c.p t t'' && Term.equiv c.p t' t'')
      "Filter: the premises' polynomials are not the conclusion's"
    need (sameSet D'' (D.filter fun d => decide (lo ≤ d ∧ d ≤ hi)))
      s!"Filter: the set is not the premise's members in [{lo}, {hi}]"
  | _, _ => .error "Filter reads e ∈ D, then lo ≤ e ≤ hi, and concludes D's members in [lo, hi]"

theorem checkFilter_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkFilter c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkFilter at h
  split at h
  next t D t' lo hi t'' D'' hf =>
    simp only [need_bind_eq_ok, need_eq_ok, Bool.and_eq_true] at h
    obtain ⟨⟨he, he'⟩, hs⟩ := h
    simp only [AllHold, Fact.Holds, and_true] at hp
    rw [hf]; simp only [Fact.Holds]
    rw [← rep_of_equiv v he, ← rep_of_equiv v he'] at hp
    exact mem_of_sameSet hs (List.mem_filter.mpr ⟨hp.1, by simpa using hp.2⟩)
  next => cases h

def filterRule : LocalRule where
  name := "Filter"
  check := checkFilter
  sound c e prem _ h v _ hp := checkFilter_sound c e prem h v hp

/-! ## Pin: e ∈ {v} gives e − v = 0 -/

def checkPin (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.set t [k]], .eq0 t' =>
    need (Poly.equiv c.p (t'.toPoly c.p) (t.toPoly c.p ++ [(-k, [])]))
      s!"Pin: the conclusion's polynomial is not the set's minus {k}"
  | _, _ => .error "Pin reads e ∈ {v} and concludes e - v = 0"

theorem checkPin_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkPin c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  unfold checkPin at h
  split at h
  next t k t' hf =>
    simp only [need_eq_ok] at h
    simp only [AllHold, Fact.Holds, List.mem_singleton, and_true] at hp
    have := Poly.equiv_sound v h
    simp only [Term.eval_toPoly, Poly.eval_append, Poly.eval_cons, Poly.eval_nil,
      Mono.eval_nil, mul_one, add_zero] at this
    rw [hf]; simp only [Fact.Holds]
    rw [this, ← Term.cast_rep, hp]; push_cast; ring
  next => cases h

def pinRule : LocalRule where
  name := "Pin"
  check := checkPin
  sound c e prem hwf h v _ hp := checkPin_sound c e prem hwf h v hp

/-! ## Invert: a·y + b ∈ D, a ≠ 0, gives y ∈ a⁻¹·(D − b) (data "a" and "b")

The check finds a⁻¹ (`modInv`) and verifies a·a⁻¹ ≡ 1, which also says a ≠ 0. The
conclusion's set is {⟦a⁻¹·(d − b)⟧ : d ∈ D}. -/

def checkInvert (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.set t D], .set t' D' => do
    let a ← Data.int e "a"
    let b ← Data.int e "b"
    let y ← needSome (Term.asVar? c.p t') "Invert: the conclusion's polynomial is not a variable"
    need (Poly.equiv c.p (t.toPoly c.p) [(a, [(y, 1)]), (b, [])])
      s!"Invert: the premise's polynomial is not {a}·y + {b}"
    let ai := modInv c.p a
    need (decide ((a * ai) % (c.p : Int) = 1)) s!"Invert: a = {a} is 0 mod p"
    need (sameSet D' (D.map fun d => (ai * (d - b)) % (c.p : Int)))
      "Invert: the conclusion's set is not a⁻¹·(D - b)"
  | _, _ => .error "Invert reads a·y + b ∈ D and concludes y ∈ a⁻¹·(D - b)"

theorem checkInvert_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkInvert c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  unfold checkInvert at h
  split at h
  next t D t' D' hf =>
    simp only [bind_eq_ok, needSome_eq_ok, need_eq_ok, decide_eq_true_eq, exists_const] at h
    obtain ⟨a, -, b, -, y, hy, heq, hinv, hs⟩ := h
    simp only [AllHold, Fact.Holds, and_true] at hp
    rw [hf]; simp only [Fact.Holds]
    have hy' := Term.eval_of_asVar? v hy
    have heq' := Poly.equiv_sound v heq
    simp only [Term.eval_toPoly, Poly.eval_cons, Mono.eval_cons, Mono.eval_nil, Poly.eval_nil,
      pow_one, mul_one, add_zero] at heq'
    have hinv' : ((a * modInv c.p a : Int) : ZMod c.p) = 1 := by
      rw [← cast_emod, hinv]; simp
    have hval : t'.eval v = ((modInv c.p a * (t.rep v - b) : Int) : ZMod c.p) := by
      push_cast
      rw [Term.cast_rep, heq', hy']
      push_cast at hinv'
      linear_combination (-(v y)) * hinv'
    rw [Term.rep_of_eval v hval]
    exact mem_of_sameSet hs (List.mem_map.mpr ⟨_, hp, rfl⟩)
  next => cases h

def invertRule : LocalRule where
  name := "Invert"
  check := checkInvert
  sound c e prem hwf h v _ hp := checkInvert_sound c e prem hwf h v hp

/-! ## ExcludeRoot: e − v ≠ 0 and e ∈ D give e ∈ D ∖ {v}

The first premise's polynomial minus the set's is a constant k, so v is ⟦−k⟧. -/

def checkExcludeRoot (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.ne0 n, .set t D], .set t' D' => do
    let k ← needSome (Poly.asConst? c.p (n.toPoly c.p ++ Poly.neg (t.toPoly c.p)))
      "ExcludeRoot: the first premise's polynomial is not the set's minus a constant"
    let r := (-k) % (c.p : Int)
    need (Term.equiv c.p t t') "ExcludeRoot: the conclusion's polynomial is not the set's"
    need (sameSet D' (D.filter (· ≠ r)))
      s!"ExcludeRoot: the conclusion's set is not the premise's without {r}"
  | _, _ => .error "ExcludeRoot reads e - v ≠ 0, then e ∈ D, and concludes e ∈ D \\ {v}"

theorem checkExcludeRoot_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkExcludeRoot c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  unfold checkExcludeRoot at h
  split at h
  next n t D t' D' hf =>
    simp only [bind_eq_ok, needSome_eq_ok, need_eq_ok, exists_const] at h
    obtain ⟨k, hk, he, hs⟩ := h
    simp only [AllHold, Fact.Holds, and_true] at hp
    obtain ⟨hn, hD⟩ := hp
    rw [hf]; simp only [Fact.Holds]
    have hk' := Poly.eval_of_asConst? v hk
    simp only [Poly.eval_append, Poly.eval_neg, Term.eval_toPoly] at hk'
    have hne : t.rep v ≠ (-k) % (c.p : Int) := by
      intro hr
      apply hn
      have ht : t.eval v = ((-k : Int) : ZMod c.p) := by
        rw [← Term.cast_rep, hr, cast_emod]
      push_cast at ht
      linear_combination hk' + ht
    rw [rep_of_equiv v he]
    exact mem_of_sameSet hs (List.mem_filter.mpr ⟨hD, by simpa using hne⟩)
  next => cases h

def excludeRootRule : LocalRule where
  name := "ExcludeRoot"
  check := checkExcludeRoot
  sound c e prem hwf h v _ hp := checkExcludeRoot_sound c e prem hwf h v hp

/-! ## ExcludeLow: e − lo ≠ 0 and lo ≤ e ≤ hi give lo + 1 ≤ e ≤ hi -/

def checkExcludeLow (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.ne0 n, .range t lo hi], .range t' lo' hi' => do
    need (Poly.equiv c.p (n.toPoly c.p) (t.toPoly c.p ++ [(-lo, [])]))
      s!"ExcludeLow: the first premise's polynomial is not the range's minus {lo}"
    need (Term.equiv c.p t t') "ExcludeLow: the conclusion's polynomial is not the range's"
    need (decide (lo' = lo + 1 ∧ hi' = hi))
      s!"ExcludeLow: [{lo'}, {hi'}] is not [{lo + 1}, {hi}]"
  | _, _ => .error "ExcludeLow reads e - lo ≠ 0, then lo ≤ e ≤ hi, and concludes lo + 1 ≤ e ≤ hi"

/-- e − j ≠ 0 says ⟦e⟧ ≠ j. -/
theorem rep_ne_of_ne0 {p : Nat} [NeZero p] (v : Nat → ZMod p) {n t : Term} {j : Int}
    (h : Poly.equiv p (n.toPoly p) (t.toPoly p ++ [(-j, [])]) = true) (hn : n.eval v ≠ 0) :
    t.rep v ≠ j := by
  intro hr
  apply hn
  have := Poly.equiv_sound v h
  simp only [Term.eval_toPoly, Poly.eval_append, Poly.eval_cons, Poly.eval_nil,
    Mono.eval_nil, mul_one, add_zero] at this
  rw [this, ← Term.cast_rep, hr]; push_cast; ring

theorem checkExcludeLow_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkExcludeLow c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  unfold checkExcludeLow at h
  split at h
  next n t lo hi t' lo' hi' hf =>
    simp only [need_bind_eq_ok, need_eq_ok, decide_eq_true_eq] at h
    obtain ⟨hn, he, rfl, rfl⟩ := h
    simp only [AllHold, Fact.Holds, and_true] at hp
    have hne := rep_ne_of_ne0 v hn hp.1
    rw [hf]; simp only [Fact.Holds]
    rw [rep_of_equiv v he]; omega
  next => cases h

def excludeLowRule : LocalRule where
  name := "ExcludeLow"
  check := checkExcludeLow
  sound c e prem hwf h v _ hp := checkExcludeLow_sound c e prem hwf h v hp

/-! ## ExcludeHigh: e − hi ≠ 0 and lo ≤ e ≤ hi give lo ≤ e ≤ hi − 1 -/

def checkExcludeHigh (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.ne0 n, .range t lo hi], .range t' lo' hi' => do
    need (Poly.equiv c.p (n.toPoly c.p) (t.toPoly c.p ++ [(-hi, [])]))
      s!"ExcludeHigh: the first premise's polynomial is not the range's minus {hi}"
    need (Term.equiv c.p t t') "ExcludeHigh: the conclusion's polynomial is not the range's"
    need (decide (lo' = lo ∧ hi' = hi - 1))
      s!"ExcludeHigh: [{lo'}, {hi'}] is not [{lo}, {hi - 1}]"
  | _, _ => .error "ExcludeHigh reads e - hi ≠ 0, then lo ≤ e ≤ hi, and concludes lo ≤ e ≤ hi - 1"

theorem checkExcludeHigh_sound (c : Cert) (e : Entry) (prem : List Fact) (hwf : c.Wf)
    (h : checkExcludeHigh c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  haveI := hwf.neZero
  unfold checkExcludeHigh at h
  split at h
  next n t lo hi t' lo' hi' hf =>
    simp only [need_bind_eq_ok, need_eq_ok, decide_eq_true_eq] at h
    obtain ⟨hn, he, rfl, rfl⟩ := h
    simp only [AllHold, Fact.Holds, and_true] at hp
    have hne := rep_ne_of_ne0 v hn hp.1
    rw [hf]; simp only [Fact.Holds]
    rw [rep_of_equiv v he]; omega
  next => cases h

def excludeHighRule : LocalRule where
  name := "ExcludeHigh"
  check := checkExcludeHigh
  sound c e prem hwf h v _ hp := checkExcludeHigh_sound c e prem hwf h v hp

/-! ## OpenGate: g ≠ 0 ⇒ lo ≤ e ≤ hi and g ≠ 0 give lo ≤ e ≤ hi -/

def checkOpenGate (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | [.gated g t lo hi, .ne0 n], .range t' lo' hi' => do
    need (Term.equiv c.p g n) "OpenGate: the second premise's polynomial is not the gate's"
    need (Term.equiv c.p t t') "OpenGate: the conclusion's polynomial is not the gated range's"
    need (decide (lo' = lo ∧ hi' = hi))
      s!"OpenGate: [{lo'}, {hi'}] is not the gated range [{lo}, {hi}]"
  | _, _ => .error "OpenGate reads g ≠ 0 ⇒ lo ≤ e ≤ hi, then g ≠ 0, and concludes lo ≤ e ≤ hi"

theorem checkOpenGate_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkOpenGate c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkOpenGate at h
  split at h
  next g t lo hi n t' lo' hi' hf =>
    simp only [need_bind_eq_ok, need_eq_ok, decide_eq_true_eq] at h
    obtain ⟨hg, he, rfl, rfl⟩ := h
    simp only [AllHold, Fact.Holds, and_true] at hp
    obtain ⟨hgate, hn⟩ := hp
    rw [hf]; simp only [Fact.Holds]
    rw [rep_of_equiv v he]
    exact hgate (by rw [Term.equiv_eval v hg]; exact hn)
  next => cases h

def openGateRule : LocalRule where
  name := "OpenGate"
  check := checkOpenGate
  sound c e prem _ h v _ hp := checkOpenGate_sound c e prem h v hp

/-! ## SumSplit: G·t₁ = 0, …, G·tₙ = 0 give e = 0, for e ≡ G·(t₁ + ⋯ + tₙ)

With G = 1 the rule reads any equations, so e ≡ G·(t₁ + ⋯ + tₙ) for premises ≡ G·tᵢ says
exactly that e is ≡ the sum of the premises' polynomials. -/

def checkSumSplit (c : Cert) (e : Entry) (prem : List Fact) : Except String Unit :=
  match prem, e.fact with
  | _ :: _, .eq0 t => do
    let s ← needSome (sumOfEqs c.p prem) "SumSplit: a premise is not an equation"
    need (Poly.equiv c.p (t.toPoly c.p) s)
      "SumSplit: the conclusion's polynomial is not the sum of the premises'"
  | _, _ => .error "SumSplit reads equations G·t_i = 0 and concludes G·(t_1 + ... + t_n) = 0"

theorem checkSumSplit_sound (c : Cert) (e : Entry) (prem : List Fact)
    (h : checkSumSplit c e prem = .ok ()) (v : Nat → ZMod c.p) (hp : AllHold v prem) :
    e.fact.Holds v := by
  unfold checkSumSplit at h
  split at h
  next t hf =>
    simp only [bind_eq_ok, needSome_eq_ok, need_eq_ok] at h
    obtain ⟨s, hs, heq⟩ := h
    rw [hf]; simp only [Fact.Holds]
    rw [← Term.eval_toPoly (p := c.p), Poly.equiv_sound v heq, sumOfEqs_eval v hs hp]
  next => cases h

def sumSplitRule : LocalRule where
  name := "SumSplit"
  check := checkSumSplit
  sound c e prem _ h v _ hp := checkSumSplit_sound c e prem h v hp

/-- The rules of this file. -/
def rangeRules : List Rule :=
  [fullRangeRule.toRule, weakenRule.toRule, hullRule.toRule, enumerateRule.toRule,
   meetRule.toRule, meetSetRule.toRule, filterRule.toRule, pinRule.toRule, invertRule.toRule,
   excludeRootRule.toRule, excludeLowRule.toRule, excludeHighRule.toRule, openGateRule.toRule,
   sumSplitRule.toRule]

end Certificates
