/-
Reading an entry's data. Each reader takes the entry and the name of a field of its data,
and returns the field's value, or an error that names the rule and the field.

The data is a rule's witness, which its check verifies, so nothing here is trusted: a
reader that misread a value could make the checker reject a step, never accept a wrong
one. The format is in certificate.py's docstring: integers, variables as indices into
"variables", polynomials as in facts, and lists of these.
-/
import Certificates.Parse

open Lean (Json)

namespace Certificates.Data

/-! ## One value -/

/-- An integer. -/
def asInt (j : Json) : Except String Int :=
  match j with
  | .num n => if n.exponent == 0 then .ok n.mantissa else .error s!"not an integer: {j.compress}"
  | _ => .error s!"not an integer: {j.compress.take 200}"

/-- A natural number. -/
def asNat (j : Json) : Except String Nat := do
  let n ← asInt j
  if n < 0 then throw s!"not a natural number: {n}" else pure n.toNat

/-- A list. -/
def asList (j : Json) : Except String (List Json) :=
  match j with
  | .arr a => .ok a.toList
  | _ => .error s!"not a list: {j.compress.take 200}"

/-- The parser's state for reading data: every variable of c, each one listed, so that a
polynomial may name any of them and an expression only their names. -/
def names (c : Cert) : Parse.Names where
  names := c.names
  index := c.names.toList.zipIdx.foldl (fun m (n, i) => m.insert n i) {}
  listed := c.names.size

/-- A variable: an index into the certificate's variables. -/
def asVar (c : Cert) (j : Json) : Except String Nat := do
  let i ← asNat j
  if i < c.names.size then pure i
  else throw s!"variable {i} is not among the {c.names.size} variables"

/-- A polynomial, written as in facts. -/
def asPoly (c : Cert) (j : Json) : Except String Poly :=
  (Parse.parsePoly j).run' (names c)

/-- A term: a polynomial, or {"written": expr} over the certificate's names. -/
def asTerm (c : Cert) (j : Json) : Except String Term := do
  let (t, s) ← (Parse.parseTerm j).run (names c)
  if s.names.size == c.names.size then pure t
  else throw s!"an expression names a variable the certificate does not: {j.compress.take 200}"

/-- A list, each member read by `f`; an error names the member. -/
def asListOf {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  let xs ← asList j
  xs.zipIdx.mapM fun (x, i) =>
    match f x with
    | .ok a => .ok a
    | .error why => .error s!"member {i}: {why}"

/-- A pair [a, b] of integers. -/
def asIntPair (j : Json) : Except String (Int × Int) := do
  match ← asList j with
  | [a, b] => pure (← asInt a, ← asInt b)
  | _ => throw s!"not a pair of integers: {j.compress.take 200}"

/-! ## A field of an entry's data -/

/-- The JSON value of data field k. -/
def field (e : Entry) (k : String) : Except String Json :=
  match e.data.getObjVal? k with
  | .ok j => .ok j
  | .error _ => .error s!"{e.rule}: data \"{k}\" is missing"

/-- Data field k, read by `f`; an error names the rule and the field. -/
def read {α : Type} (f : Json → Except String α) (e : Entry) (k : String) : Except String α := do
  match f (← field e k) with
  | .ok a => pure a
  | .error why => throw s!"{e.rule}: data \"{k}\": {why}"

/-- Data field k, an integer. -/
def int (e : Entry) (k : String) : Except String Int := read asInt e k

/-- Data field k, a natural number. -/
def nat (e : Entry) (k : String) : Except String Nat := read asNat e k

/-- Data field k, a variable. -/
def var (c : Cert) (e : Entry) (k : String) : Except String Nat := read (asVar c) e k

/-- Data field k, a polynomial. -/
def poly (c : Cert) (e : Entry) (k : String) : Except String Poly := read (asPoly c) e k

/-- Data field k, a term. -/
def term (c : Cert) (e : Entry) (k : String) : Except String Term := read (asTerm c) e k

/-- Data field k, a list of integers. -/
def ints (e : Entry) (k : String) : Except String (List Int) := read (asListOf asInt) e k

/-- Data field k, a list of natural numbers. -/
def nats (e : Entry) (k : String) : Except String (List Nat) := read (asListOf asNat) e k

/-- Data field k, a list of variables. -/
def vars (c : Cert) (e : Entry) (k : String) : Except String (List Nat) :=
  read (asListOf (asVar c)) e k

/-- Data field k, a list of polynomials. -/
def polys (c : Cert) (e : Entry) (k : String) : Except String (List Poly) :=
  read (asListOf (asPoly c)) e k

/-- Data field k, a list of terms. -/
def terms (c : Cert) (e : Entry) (k : String) : Except String (List Term) :=
  read (asListOf (asTerm c)) e k

/-- Data field k, a list of lists of integers. -/
def intLists (e : Entry) (k : String) : Except String (List (List Int)) :=
  read (asListOf (asListOf asInt)) e k

/-- Data field k, a list of pairs [a, b] of integers. -/
def intPairs (e : Entry) (k : String) : Except String (List (Int × Int)) :=
  read (asListOf asIntPair) e k

end Certificates.Data
