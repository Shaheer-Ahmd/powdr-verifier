/-
Reading a certificate's JSON (format "polysolver-certificate", version 2) into a `Cert`.

The format is the docstring of certificate.py. A polynomial's variable i is variable i of
"variables". A written expression names its variables; a name among "variables" is that
variable, and any other name becomes a new variable, numbered after them. So that the two
never meet, a polynomial of a fact or of "inverses" must name one of "variables" by index.
The parser checks the format only: no step's rule is looked at here.
-/
import Lean.Data.Json
import Certificates.Semantics

open Lean (Json)

namespace Certificates.Parse

/-- The parser's state: every variable's name, and each name's index. -/
structure Names where
  names : Array String
  index : Std.HashMap String Nat
  /-- How many variables "variables" lists. -/
  listed : Nat

abbrev P := StateT Names (Except String)

def field (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"missing field \"{k}\" in {j.compress.take 200}"

def int (j : Json) : Except String Int :=
  match j with
  | .num n => if n.exponent == 0 then .ok n.mantissa else .error s!"not an integer: {j}"
  | _ => .error s!"not an integer: {j.compress.take 200}"

def nat (j : Json) : Except String Nat := do
  let n ← int j
  if n < 0 then throw s!"not a natural number: {n}" else pure n.toNat

def arr (j : Json) : Except String (List Json) :=
  match j with
  | .arr a => .ok a.toList
  | _ => .error s!"not a list: {j.compress.take 200}"

def str (j : Json) : Except String String :=
  match j with
  | .str s => .ok s
  | _ => .error s!"not a string: {j.compress.take 200}"

/-- A variable index that "variables" lists. -/
def listedVar (j : Json) : P Nat := do
  let i ← nat j
  if i < (← get).listed then pure i
  else throw s!"variable {i} is not among the {(← get).listed} of \"variables\""

/-- [[i, exp], ...] -/
def parseMono (j : Json) : P Mono := do
  (← arr j).mapM fun f => do
    match ← arr f with
    | [i, k] => return (← listedVar i, ← nat k)
    | _ => throw s!"not [variable, exponent]: {f.compress}"

/-- [[coeff, monomial], ...] -/
def parsePoly (j : Json) : P Poly := do
  (← arr j).mapM fun t => do
    match ← arr t with
    | [c, m] => return (← int c, ← parseMono m)
    | _ => throw s!"not [coefficient, monomial]: {t.compress.take 200}"

/-- A name's variable, added after the others if it is new. -/
def nameVar (name : String) : P Nat := do
  let s ← get
  match s.index[name]? with
  | some i => pure i
  | none =>
    set { s with names := s.names.push name, index := s.index.insert name s.names.size }
    pure s.names.size

/-- int | str | ["-", e] | [a, op, b] with op in "+", "-", "*" -/
partial def parseExpr (j : Json) : P Expr := do
  match j with
  | .num _ => return .num (← int j)
  | .str name => return .var (← nameVar name)
  | .arr #[.str "-", a] => return .neg (← parseExpr a)
  | .arr #[a, .str "+", b] => return .add (← parseExpr a) (← parseExpr b)
  | .arr #[a, .str "-", b] => return .sub (← parseExpr a) (← parseExpr b)
  | .arr #[a, .str "*", b] => return .mul (← parseExpr a) (← parseExpr b)
  | _ => throw s!"not an expression: {j.compress.take 200}"

/-- poly | {"written": expr} -/
def parseTerm (j : Json) : P Term := do
  match j with
  | .arr _ => return .poly (← parsePoly j)
  | .obj _ => return .written (← parseExpr (← field j "written"))
  | _ => throw s!"not a term: {j.compress.take 200}"

/-- term | {"c": term, "a": branch, "b": branch} -/
partial def parseBranch (j : Json) : P Branch := do
  match j.getObjVal? "c" with
  | .ok c =>
    return .case (← parseTerm c) (← parseBranch (← field j "a")) (← parseBranch (← field j "b"))
  | .error _ => return .term (← parseTerm j)

partial def parseFact (j : Json) : P Fact := do
  let get k := liftM (m := Except String) (field j k)
  match ← str (← get "kind") with
  | "eq0" => return .eq0 (← parseTerm (← get "e"))
  | "ne0" => return .ne0 (← parseTerm (← get "e"))
  | "range" => return .range (← parseTerm (← get "e")) (← int (← get "lo")) (← int (← get "hi"))
  | "set" => return .set (← parseTerm (← get "e")) (← (← arr (← get "values")).mapM fun x => int x)
  | "irange" => return .irange (← parsePoly (← get "e")) (← int (← get "L")) (← int (← get "H"))
  | "onehot" => return .onehot (← (← arr (← get "xs")).mapM listedVar)
  | "gated" =>
    return .gated (← parseTerm (← get "g")) (← parseTerm (← get "e")) (← int (← get "lo"))
      (← int (← get "hi"))
  | "anyof" =>
    return .anyof (← (← arr (← get "options")).mapM fun o => do (← arr o).mapM parseFact)
  | "bottom" => return .bottom
  | "case" =>
    return .case (← listedVar (← get "f")) (← parseTerm (← get "c")) (← parseBranch (← get "a"))
      (← parseBranch (← get "b"))
  | k => throw s!"unknown fact kind: {k}"

/-- Data "discharges": per premise, one leaf id or a list of them. -/
def parseDischarges (j : Json) : Except String (List (List Nat)) := do
  (← arr j).mapM fun d => match d with
    | .arr _ => do (← arr d).mapM nat
    | _ => do return [← nat d]

def parseEntry (j : Json) : P Entry := do
  let get k := liftM (m := Except String) (field j k)
  let id ← nat (← get "id")
  let rule ← str (← get "rule")
  let premises ← (← arr (← get "premises")).mapM fun x => nat x
  let fact ← parseFact (← get "fact")
  let data := j.getObjValD "data"
  let discharges ← match data.getObjVal? "discharges" with
    | .ok d => parseDischarges d
    | .error _ => pure []
  return { id, rule, premises, fact, discharges, data }

def parseAnswer (j : Json) : Except String Answer := do
  let name ← str (← field j "name")
  let implied ← match ← str (← field j "verdict") with
    | "implied" => pure true
    | "unknown" => pure false
    | v => throw s!"unknown verdict: {v}"
  let proof ← match j.getObjValD "proof" with
    | .null => pure none
    | n => some <$> nat n
  return { name, implied, proof }

/-- A certificate, from its JSON. -/
def parseCert (j : Json) : Except String Cert := do
  unless j.getObjValD "format" == .str "polysolver-certificate" do
    throw "not a polysolver-certificate"
  unless j.getObjValD "version" == (2 : Nat) do throw "not format version 2"
  let p ← nat (← field j "p")
  let listed ← (← arr (← field j "variables")).mapM str
  let index := listed.zipIdx.foldl (fun m (n, i) => m.insert n i) (∅ : Std.HashMap String Nat)
  unless index.size == listed.length do throw "two variables have the same name"
  let names : Names := { names := listed.toArray, index, listed := listed.length }
  let go : P Cert := do
    let fresh ← (← arr (← field j "fresh")).mapM listedVar
    let inverses ← match ← field j "inverses" with
      | .obj kvs => kvs.toList.mapM fun (k, d) => do
        match k.toNat? with
        | some i => if i < listed.length then return (i, ← parsePoly d)
                    else throw s!"inverse of variable {i}, not among \"variables\""
        | none => throw s!"inverses: key {k} is not a variable"
      | _ => throw "inverses is not an object"
    let entries ← (← arr (← field j "entries")).mapM parseEntry
    let answers ← (← arr (← field j "answers")).mapM fun x => parseAnswer x
    return { p, names := (← get).names, fresh, inverses, entries, answers }
  (·.1) <$> go.run names

/-- A certificate, from a JSON file's text. -/
def parseCertString (s : String) : Except String Cert := do
  parseCert (← Json.parse s)

end Certificates.Parse
