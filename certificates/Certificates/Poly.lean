/-
Computing with polynomials: a normal form, sums, products, powers, and substitution
x ≔ t, each proved to keep `eval` (or, for substitution, to give the value at x ≔ t).

Soundness needs only these `eval` lemmas. The normal form is canonical (sorted, with like
terms merged and coefficients reduced mod p), so that two polynomials that are ≡ have the
same normal form, but no proof relies on that: if it failed, the checker would reject a
step, never accept a wrong one.
-/
import Certificates.Semantics
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Certificates

/-! ## Computations -/

/-- An order on monomials (lexicographic), for the normal form only. -/
def Mono.lt : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | (x, k) :: m, (y, l) :: n => x < y || (x == y && (k < l || (k == l && Mono.lt m n)))

/-- x^k times m, for m sorted by variable with no zero exponent; the result is too. -/
def Mono.insertVar (x k : Nat) : Mono → Mono
  | [] => if k = 0 then [] else [(x, k)]
  | (y, l) :: m =>
    if k = 0 then (y, l) :: m
    else if x = y then (y, k + l) :: m
    else if x < y then (x, k) :: (y, l) :: m
    else (y, l) :: Mono.insertVar x k m

/-- A monomial's normal form: sorted by variable, each variable once, no zero exponent. -/
def Mono.norm (m : Mono) : Mono := m.foldr (fun t acc => Mono.insertVar t.1 t.2 acc) []

/-- c·m plus e, for e in normal form; the result is too. -/
def Poly.insertTerm (p : Nat) (c : Int) (m : Mono) : Poly → Poly
  | [] => if c % (p : Int) = 0 then [] else [(c % (p : Int), m)]
  | (d, n) :: e =>
    if c % (p : Int) = 0 then (d, n) :: e
    else if m = n then
      (if (c + d) % (p : Int) = 0 then e else ((c + d) % (p : Int), n) :: e)
    else if Mono.lt m n then (c % (p : Int), m) :: (d, n) :: e
    else (d, n) :: Poly.insertTerm p c m e

/-- A polynomial's normal form: like terms merged, coefficients in [1, p), sorted. -/
def Poly.norm (p : Nat) (e : Poly) : Poly :=
  e.foldr (fun t acc => Poly.insertTerm p t.1 (Mono.norm t.2) acc) []

/-- The polynomial x. -/
def Poly.var (x : Nat) : Poly := [(1, [(x, 1)])]

/-- The polynomial 1. -/
def Poly.one : Poly := [(1, [])]

/-- −e. -/
def Poly.neg (e : Poly) : Poly := e.map fun t => (-t.1, t.2)

/-- k·e. -/
def Poly.scale (k : Int) (e : Poly) : Poly := e.map fun t => (k * t.1, t.2)

/-- a·b, every term of a times every term of b, not normalized. -/
def Poly.mulRaw (a b : Poly) : Poly :=
  a.flatMap fun t => b.map fun u => (t.1 * u.1, t.2 ++ u.2)

/-- a·b in normal form. -/
def Poly.mul (p : Nat) (a b : Poly) : Poly := Poly.norm p (Poly.mulRaw a b)

/-- a^k in normal form. -/
def Poly.pow (p : Nat) (a : Poly) : Nat → Poly
  | 0 => Poly.one
  | k + 1 => Poly.mul p a (Poly.pow p a k)

/-- A monomial with x replaced by t. -/
def Mono.subst (p : Nat) (x : Nat) (t : Poly) (m : Mono) : Poly :=
  m.foldr (fun yk acc =>
    Poly.mul p (if yk.1 = x then Poly.pow p t yk.2 else [(1, [yk])]) acc) Poly.one

/-- e[x ≔ t], in normal form. -/
def Poly.subst (p : Nat) (x : Nat) (t : Poly) (e : Poly) : Poly :=
  Poly.norm p (e.flatMap fun u => Poly.scale u.1 (Mono.subst p x t u.2))

/-- An expression, expanded. -/
def Expr.toPoly (p : Nat) : Expr → Poly
  | .num c => [(c, [])]
  | .var x => Poly.var x
  | .neg a => Poly.neg (a.toPoly p)
  | .add a b => Poly.norm p (a.toPoly p ++ b.toPoly p)
  | .sub a b => Poly.norm p (a.toPoly p ++ Poly.neg (b.toPoly p))
  | .mul a b => Poly.mul p (a.toPoly p) (b.toPoly p)

/-- A term, expanded. -/
def Term.toPoly (p : Nat) : Term → Poly
  | .poly e => e
  | .written e => e.toPoly p

/-- e ≡ 0: e's normal form is empty. -/
def Poly.isZero (p : Nat) (e : Poly) : Bool := (Poly.norm p e).isEmpty

/-- a ≡ b: a − b ≡ 0. -/
def Poly.equiv (p : Nat) (a b : Poly) : Bool := Poly.isZero p (a ++ Poly.neg b)

/-! ## Values -/

section Lemmas

variable {p : Nat} (v : Nat → ZMod p)

@[simp] theorem Mono.eval_nil : Mono.eval v [] = 1 := rfl

@[simp] theorem Mono.eval_cons (x k : Nat) (m : Mono) :
    Mono.eval v ((x, k) :: m) = v x ^ k * Mono.eval v m := by
  simp [Mono.eval]

@[simp] theorem Mono.eval_append (m n : Mono) :
    Mono.eval v (m ++ n) = Mono.eval v m * Mono.eval v n := by
  simp [Mono.eval, List.prod_append]

@[simp] theorem Poly.eval_nil : Poly.eval v [] = 0 := rfl

@[simp] theorem Poly.eval_cons (c : Int) (m : Mono) (e : Poly) :
    Poly.eval v ((c, m) :: e) = (c : ZMod p) * Mono.eval v m + Poly.eval v e := by
  simp [Poly.eval]

@[simp] theorem Poly.eval_append (a b : Poly) :
    Poly.eval v (a ++ b) = Poly.eval v a + Poly.eval v b := by
  simp [Poly.eval, List.sum_append]

theorem Mono.eval_insertVar (x k : Nat) (m : Mono) :
    Mono.eval v (Mono.insertVar x k m) = v x ^ k * Mono.eval v m := by
  induction m with
  | nil => by_cases hk : k = 0 <;> simp [Mono.insertVar, hk]
  | cons yl m ih =>
    obtain ⟨y, l⟩ := yl
    simp only [Mono.insertVar]
    by_cases hk : k = 0
    · simp [hk]
    by_cases hxy : x = y
    · subst hxy; simp [hk, pow_add, mul_assoc]
    by_cases hlt : x < y
    · simp [hk, hxy, hlt]
    · simp [hk, hxy, hlt, ih]; ring

theorem Mono.eval_norm (m : Mono) : Mono.eval v (Mono.norm m) = Mono.eval v m := by
  induction m with
  | nil => rfl
  | cons xk m ih =>
    obtain ⟨x, k⟩ := xk
    simp only [Mono.norm, List.foldr_cons] at ih ⊢
    rw [Mono.eval_insertVar, ih, Mono.eval_cons]

/-- Reducing a coefficient mod p keeps its value. -/
theorem cast_emod (c : Int) : ((c % (p : Int) : Int) : ZMod p) = (c : ZMod p) :=
  ZMod.intCast_mod c p

theorem cast_eq_zero_of_emod {c : Int} (h : c % (p : Int) = 0) : (c : ZMod p) = 0 := by
  rw [← cast_emod, h, Int.cast_zero]

theorem Poly.eval_insertTerm (c : Int) (m : Mono) (e : Poly) :
    Poly.eval v (Poly.insertTerm p c m e) = (c : ZMod p) * Mono.eval v m + Poly.eval v e := by
  induction e with
  | nil =>
    by_cases hc : c % (p : Int) = 0
    · simp [Poly.insertTerm, hc, cast_eq_zero_of_emod hc]
    · simp [Poly.insertTerm, hc]
  | cons dn e ih =>
    obtain ⟨d, n⟩ := dn
    simp only [Poly.insertTerm]
    by_cases hc : c % (p : Int) = 0
    · simp [hc, cast_eq_zero_of_emod hc]
    by_cases hmn : m = n
    · subst hmn
      by_cases hs : (c + d) % (p : Int) = 0
      · have := cast_eq_zero_of_emod (p := p) hs
        push_cast at this
        simp only [hc, hs, if_true, if_false, Poly.eval_cons]
        linear_combination (-(Mono.eval v m)) * this
      · simp only [hc, hs, if_true, if_false, Poly.eval_cons, cast_emod]
        push_cast; ring
    by_cases hlt : Mono.lt m n = true
    · simp [hc, hmn, hlt]
    · simp only [hc, hmn, hlt, if_false, Bool.false_eq_true, Poly.eval_cons, ih]; ring

@[simp] theorem Poly.eval_norm (e : Poly) : Poly.eval v (Poly.norm p e) = Poly.eval v e := by
  induction e with
  | nil => rfl
  | cons cm e ih =>
    obtain ⟨c, m⟩ := cm
    simp only [Poly.norm, List.foldr_cons] at ih ⊢
    rw [Poly.eval_insertTerm, ih, Mono.eval_norm, Poly.eval_cons]

@[simp] theorem Poly.eval_var (x : Nat) : Poly.eval v (Poly.var x) = v x := by
  simp [Poly.var]

@[simp] theorem Poly.eval_one : Poly.eval v Poly.one = 1 := by
  simp [Poly.one]

@[simp] theorem Poly.eval_neg (e : Poly) : Poly.eval v (Poly.neg e) = -Poly.eval v e := by
  induction e with
  | nil => simp [Poly.neg]
  | cons cm e ih =>
    obtain ⟨c, m⟩ := cm
    simp only [Poly.neg, List.map_cons] at ih ⊢
    rw [Poly.eval_cons, ih, Poly.eval_cons]; push_cast; ring

@[simp] theorem Poly.eval_scale (k : Int) (e : Poly) :
    Poly.eval v (Poly.scale k e) = (k : ZMod p) * Poly.eval v e := by
  induction e with
  | nil => simp [Poly.scale]
  | cons cm e ih =>
    obtain ⟨c, m⟩ := cm
    simp only [Poly.scale, List.map_cons] at ih ⊢
    rw [Poly.eval_cons, ih, Poly.eval_cons]; push_cast; ring

theorem Poly.eval_mulRaw (a b : Poly) :
    Poly.eval v (Poly.mulRaw a b) = Poly.eval v a * Poly.eval v b := by
  induction a with
  | nil => simp [Poly.mulRaw]
  | cons cm a ih =>
    obtain ⟨c, m⟩ := cm
    simp only [Poly.mulRaw, List.flatMap_cons] at ih ⊢
    rw [Poly.eval_append, ih, Poly.eval_cons, add_mul]
    congr 1
    clear ih
    induction b with
    | nil => simp
    | cons dn b ihb =>
      obtain ⟨d, n⟩ := dn
      simp only [List.map_cons, Poly.eval_cons, Mono.eval_append] at ihb ⊢
      rw [ihb]; push_cast; ring

@[simp] theorem Poly.eval_mul (a b : Poly) :
    Poly.eval v (Poly.mul p a b) = Poly.eval v a * Poly.eval v b := by
  simp [Poly.mul, Poly.eval_mulRaw]

@[simp] theorem Poly.eval_pow (a : Poly) (k : Nat) :
    Poly.eval v (Poly.pow p a k) = Poly.eval v a ^ k := by
  induction k with
  | zero => simp [Poly.pow]
  | succ k ih => simp [Poly.pow, ih, pow_succ, mul_comm]

theorem Mono.eval_subst (x : Nat) (t : Poly) (m : Mono) :
    Poly.eval v (Mono.subst p x t m) = Mono.eval (Function.update v x (Poly.eval v t)) m := by
  induction m with
  | nil => simp [Mono.subst]
  | cons yk m ih =>
    obtain ⟨y, k⟩ := yk
    simp only [Mono.subst, List.foldr_cons] at ih ⊢
    rw [Poly.eval_mul, ih, Mono.eval_cons]
    congr 1
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]

theorem Poly.eval_subst (x : Nat) (t : Poly) (e : Poly) :
    Poly.eval v (Poly.subst p x t e) = Poly.eval (Function.update v x (Poly.eval v t)) e := by
  simp only [Poly.subst, Poly.eval_norm]
  induction e with
  | nil => simp
  | cons cm e ih =>
    obtain ⟨c, m⟩ := cm
    rw [List.flatMap_cons, Poly.eval_append, ih, Poly.eval_scale, Mono.eval_subst,
      Poly.eval_cons]

/-- Where x already has t's value, substituting t for x keeps a polynomial's value. -/
theorem Poly.eval_subst_self {x : Nat} {t : Poly} (h : v x = Poly.eval v t) (e : Poly) :
    Poly.eval v (Poly.subst p x t e) = Poly.eval v e := by
  rw [Poly.eval_subst, ← h, Function.update_eq_self]

@[simp] theorem Expr.eval_toPoly (e : Expr) : Poly.eval v (e.toPoly p) = e.eval v := by
  induction e with
  | num c => simp [Expr.toPoly, Expr.eval]
  | var x => simp [Expr.toPoly, Expr.eval]
  | neg a ih => simp [Expr.toPoly, Expr.eval, ih]
  | add a b iha ihb => simp [Expr.toPoly, Expr.eval, iha, ihb]
  | sub a b iha ihb => simp [Expr.toPoly, Expr.eval, iha, ihb, sub_eq_add_neg]
  | mul a b iha ihb => simp [Expr.toPoly, Expr.eval, iha, ihb]

@[simp] theorem Term.eval_toPoly (t : Term) : Poly.eval v (t.toPoly p) = t.eval v := by
  cases t <;> simp [Term.toPoly, Term.eval]

theorem Poly.isZero_sound {e : Poly} (h : Poly.isZero p e = true) : Poly.eval v e = 0 := by
  rw [← Poly.eval_norm (p := p)]
  simp only [Poly.isZero, List.isEmpty_iff] at h
  rw [h, Poly.eval_nil]

theorem Poly.equiv_sound {a b : Poly} (h : Poly.equiv p a b = true) :
    Poly.eval v a = Poly.eval v b := by
  have := Poly.isZero_sound v h
  rw [Poly.eval_append, Poly.eval_neg] at this
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact this)

end Lemmas

end Certificates
