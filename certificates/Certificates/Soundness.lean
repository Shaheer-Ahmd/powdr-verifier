/-
The main theorem: a certificate the checker accepts means what Semantics.lean says.

    theorem check_sound (c : Cert) (h : check c = true) : c.Sound

The proof follows the checker. `Cert.wellFormed` gives `Cert.Wf`. Reading the entries in
order keeps an invariant (`Inv`): each accepted entry's fact follows from the leaves it
rests on (`Follows`), by its rule's soundness and its premises' invariant. An implied
answer that passes is an accepted entry that rests only on Input and Def leaves, and a
model's values make a lawful valuation (`lawful_value`).
-/
import Certificates.Check

namespace Certificates

/-! ## Lookups -/

theorem find?_id {e : Entry} :
    ∀ {es : List Entry}, es.Pairwise (fun a b => a.id < b.id) → e ∈ es →
      es.find? (·.id == e.id) = some e
  | a :: es, hp, he => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · have hlt := hp.1 e he
      rw [List.find?_cons]
      have : (a.id == e.id) = false := by simp; omega
      simp only [this]
      exact find?_id hp.2 he

theorem entry?_of_mem {c : Cert} (hp : c.entries.Pairwise (fun a b => a.id < b.id))
    {e : Entry} (he : e ∈ c.entries) : c.entry? e.id = some e :=
  find?_id hp he

theorem pairwise_of_idsIncrease :
    ∀ {es : List Entry}, idsIncrease es = true → es.Pairwise (fun a b => a.id < b.id)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: es, h => by
    simp only [idsIncrease, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrest := pairwise_of_idsIncrease h.2
    refine List.Pairwise.cons (fun x hx => ?_) hrest
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp hrest).1 x hx)

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | (k, b') :: l, h => by
    rw [List.lookup_cons] at h
    by_cases hk : a = k
    · subst hk; simp at h; simp [h]
    · have : (a == k) = false := by simpa using hk
      simp only [this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-! ## The well-formedness checks -/

theorem wf_of_wellFormed {c : Cert} (h : c.wellFormed = .ok ()) : c.Wf := by
  unfold Cert.wellFormed at h
  split at h
  · cases h
  rename_i hp
  split at h
  · cases h
  rename_i hids
  split at h
  · cases h
  rename_i hinv
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hp hids hinv
  refine ⟨Nat.prime_def_minFac.mpr ⟨by omega, hp.2⟩, hp.1, pairwise_of_idsIncrease hids, ?_⟩
  intro i d hd x hx
  have hmem := lookup_mem hd
  simp only [inversesPlain, List.all_eq_true] at hinv
  have := hinv _ hmem x hx
  simpa using this

/-! ## Models give lawful valuations -/

theorem Mono.eval_congr {p : Nat} {v w : Nat → ZMod p} :
    ∀ {m : Mono}, (∀ x ∈ m.map (·.1), v x = w x) → Mono.eval v m = Mono.eval w m
  | [], _ => rfl
  | (x, k) :: m, h => by
    simp only [List.map_cons, List.mem_cons] at h
    rw [Mono.eval_cons, Mono.eval_cons, h x (.inl rfl), Mono.eval_congr fun y hy => h y (.inr hy)]

theorem Poly.eval_congr {p : Nat} {v w : Nat → ZMod p} {e : Poly}
    (h : ∀ x ∈ Poly.vars e, v x = w x) : Poly.eval v e = Poly.eval w e := by
  simp only [Poly.vars, List.mem_dedup, List.mem_flatMap] at h
  induction e with
  | nil => rfl
  | cons cm e ih =>
    obtain ⟨c, m⟩ := cm
    rw [Poly.eval_cons, Poly.eval_cons,
      Mono.eval_congr fun x hx => h x ⟨(c, m), List.mem_cons_self .., hx⟩,
      ih fun x ⟨t, ht, hx⟩ => h x ⟨t, List.mem_cons_of_mem _ ht, hx⟩]

theorem lawful_value {c : Cert} (hwf : c.Wf) (M : Nat → ZMod c.p) : c.Lawful (c.value M) := by
  intro i d hd
  have hplain := hwf.2.2.2 i d hd
  have : Poly.eval M d = Poly.eval (c.value M) d :=
    Poly.eval_congr fun x hx => by simp [Cert.value, hplain x hx]
  simp [Cert.value, hd, this]

/-! ## Each rule, by name -/

theorem checkRule_sound {c : Cert} {below : Nat → List Nat} {e : Entry} {prem : List Fact}
    (hwf : c.Wf) (hleaf : isLeaf e.rule = false) (h : checkRule c below e prem = .ok ())
    (hprem : List.Forall₂ (fun q φ => Follows c (below q) φ) e.premises prem) :
    Follows c (e.restsOn below) e.fact := by
  unfold checkRule at h
  split at h
  · rename_i r _
    exact r.sound c below e prem hwf hleaf h hprem
  · split at h <;> cases h

theorem premiseFacts_ok {S : State} {id : Nat} :
    ∀ {qs : List Nat} {prem : List Fact}, premiseFacts S id qs = .ok prem →
      List.Forall₂ (fun q φ => ∃ r, S.status[q]? = some (.ok φ r)) qs prem
  | [], prem, h => by
    simp only [premiseFacts, Except.ok.injEq] at h; subst h; exact .nil
  | q :: qs, prem, h => by
    unfold premiseFacts at h
    split at h
    · rename_i φ r hq
      split at h
      · rename_i φs hrest
        simp only [Except.ok.injEq] at h; subst h
        exact .cons ⟨r, hq⟩ (premiseFacts_ok hrest)
      · cases h
    · cases h
    · cases h

/-! ## The invariant -/

/-- The invariant after some entries, with `rest` still to read: every entry read has a
smaller id than those to come, and each accepted entry is an entry of `c`, with its fact
and rule, whose fact follows from the leaves it rests on. -/
def Inv (c : Cert) (S : State) (rest : List Entry) : Prop :=
  (∀ i st, S.status[i]? = some st → ∀ e ∈ rest, i < e.id) ∧
  ∀ i φ r, S.status[i]? = some (.ok φ r) →
    (∃ e, c.entry? i = some e ∧ e.fact = φ ∧ e.rule = r) ∧ Follows c (S.leaves[i]?.getD []) φ

theorem entryStatus_sound {c : Cert} {S : State} {e : Entry} {rest : List Entry}
    (hwf : c.Wf) (hinv : Inv c S (e :: rest)) (he : e ∈ c.entries) {φ : Fact} {r : String}
    (h : entryStatus c S e = .ok φ r) :
    φ = e.fact ∧ r = e.rule ∧ Follows c (e.restsOn fun q => S.leaves[q]?.getD []) e.fact := by
  have hentry := entry?_of_mem hwf.2.2.1 he
  unfold entryStatus at h
  split at h
  · rename_i hleaf
    unfold leafStatus at h
    split at h
    · cases h
    split at h
    · cases h
      refine ⟨rfl, rfl, fun v _ hl => ?_⟩
      have := hl e.id (by simp [Entry.restsOn, hleaf])
      exact this e hentry
    · cases h
  · rename_i hleaf
    simp only [Bool.not_eq_true] at hleaf
    split at h
    · cases h
    rename_i prem hprem
    split at h
    · rename_i hcheck
      cases h
      refine ⟨rfl, rfl, checkRule_sound hwf hleaf hcheck ?_⟩
      exact (premiseFacts_ok hprem).imp fun q φ ⟨r, hq⟩ => (hinv.2 q φ r hq).2
    · cases h

theorem inv_step {c : Cert} {S : State} {e : Entry} {rest : List Entry} (hwf : c.Wf)
    (hinv : Inv c S (e :: rest)) (he : e ∈ c.entries)
    (hp : (e :: rest).Pairwise (fun a b => a.id < b.id)) : Inv c (step c S e) rest := by
  rw [List.pairwise_cons] at hp
  constructor
  · intro i st hi e' he'
    simp only [step, Std.HashMap.getElem?_insert, beq_iff_eq] at hi
    split at hi
    · rename_i hid; subst hid; exact hp.1 e' he'
    · exact hinv.1 i st hi e' (List.mem_cons_of_mem _ he')
  · intro i φ r hi
    simp only [step, Std.HashMap.getElem?_insert, beq_iff_eq] at hi ⊢
    split at hi
    · rename_i hid
      subst hid
      simp only [Option.some.injEq] at hi
      obtain ⟨rfl, rfl, hf⟩ := entryStatus_sound hwf hinv he hi
      refine ⟨⟨e, entry?_of_mem hwf.2.2.1 he, rfl, rfl⟩, ?_⟩
      simpa using hf
    · rename_i hid
      rw [if_neg hid]
      exact hinv.2 i φ r hi

theorem inv_foldl {c : Cert} (hwf : c.Wf) :
    ∀ {rest : List Entry} {S : State}, (∀ e ∈ rest, e ∈ c.entries) →
      rest.Pairwise (fun a b => a.id < b.id) → Inv c S rest → Inv c (rest.foldl (step c) S) []
  | [], _, _, _, hinv => ⟨fun _ _ _ _ h => absurd h List.not_mem_nil, hinv.2⟩
  | e :: rest, S, hmem, hp, hinv => by
    rw [List.foldl_cons]
    exact inv_foldl hwf (fun e' he' => hmem e' (List.mem_cons_of_mem _ he'))
      (List.pairwise_cons.mp hp).2
      (inv_step hwf hinv (hmem e (List.mem_cons_self ..)) hp)

theorem leaves_foldl (c : Cert) :
    ∀ (rest : List Entry) (S : State),
      (rest.foldl (step c) S).leaves =
        rest.foldl (fun m e => m.insert e.id (e.restsOn fun q => m[q]?.getD [])) S.leaves
  | [], _ => rfl
  | e :: rest, S => by
    rw [List.foldl_cons, List.foldl_cons, leaves_foldl c rest]
    rfl

theorem state_leaves (c : Cert) : c.state.leaves = c.leaves :=
  leaves_foldl c c.entries {}

theorem inv_state {c : Cert} (hwf : c.Wf) : Inv c c.state [] :=
  inv_foldl hwf (fun _ h => h) hwf.2.2.1
    ⟨fun _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩

/-! ## The main theorem -/

theorem checkAnswer_ok {S : State} {a : Answer} (ha : a.implied = true)
    (h : (checkAnswer S a).passes = true) :
    ∃ i φ r, a.proof = some i ∧ S.status[i]? = some (.ok φ r) ∧
      ∀ l ∈ S.leaves[i]?.getD [], inputOrDef S l = true := by
  unfold checkAnswer at h
  simp only [ha, Bool.not_true, Bool.false_eq_true, if_false] at h
  split at h
  · simp [Outcome.passes] at h
  rename_i i hi
  split at h
  · simp [Outcome.passes] at h
  · simp [Outcome.passes] at h
  rename_i φ r hφ
  split at h
  · simp [Outcome.passes] at h
  rename_i hfind
  rw [List.find?_eq_none] at hfind
  exact ⟨i, φ, r, hi, hφ, fun l hl => by simpa using hfind l hl⟩

theorem check_sound (c : Cert) (h : check c = true) : c.Sound := by
  unfold check Cert.outcomes at h
  split at h
  · rename_i os hos
    split at hos
    · cases hos
    rename_i hwf
    simp only [Except.ok.injEq] at hos
    subst hos
    have hwf := wf_of_wellFormed hwf
    refine ⟨hwf.1, hwf.2.1, fun a ha himp => ?_⟩
    simp only [List.all_map, List.all_eq_true, Function.comp_apply] at h
    obtain ⟨i, φ, r, hproof, hst, hleaves⟩ := checkAnswer_ok himp (h a ha)
    obtain ⟨⟨e, he, rfl, -⟩, hfollows⟩ := (inv_state hwf).2 i φ r hst
    have hleaves' := hleaves
    rw [state_leaves] at hleaves' hfollows
    refine ⟨i, e, hproof, he, fun l hl => ?_, fun M hM => ?_⟩
    · have := hleaves l (by rwa [state_leaves])
      unfold inputOrDef at this
      split at this
      · rename_i ψ rl hl'
        obtain ⟨⟨leaf, hleaf, -, rfl⟩, -⟩ := (inv_state hwf).2 l ψ rl hl'
        exact ⟨leaf, hleaf, by simpa using this⟩
      · cases this
    · exact hfollows (c.value M) (lawful_value hwf M) hM
  · cases h

end Certificates
