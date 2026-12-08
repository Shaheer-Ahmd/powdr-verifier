/-
The checker. `check c` is true when the certificate is well formed and every answer whose
verdict is implied passes. Soundness.lean proves that then `c.Sound` holds.

It reads the entries in order. Each entry gets a status: its fact, if its step checks and
its premises did, or else the first entry that failed and why. A leaf (Input, Def, Name,
Assume) is accepted as it is, and a Hole is rejected. Any other entry needs every premise
to be an earlier entry that was accepted, and its rule's check (`rules`) to pass. Each
entry also gets the leaves it rests on, as `Cert.leaves` finds them.

An implied answer passes when its proof entry was accepted and rests only on Input and Def
leaves.
-/
import Certificates.Rules.Equality
import Certificates.Rules.Ranges
import Certificates.Rules.NonzeroAndContradiction
import Certificates.Rules.Integer
import Certificates.Rules.Cases

namespace Certificates

/-- Every rule of the calculus, by name. -/
def allRules : List String :=
  ["Zero", "Match", "SumSplit", "Rewrite",
   "FullRange", "Weaken", "Hull", "Enumerate", "Meet", "MeetSet", "Filter", "Pin", "Invert",
   "ExcludeRoot", "ExcludeLow", "ExcludeHigh", "OpenGate",
   "CaseZero", "CaseNonzero", "Define",
   "AnyOf", "ExFalso", "EmptySet", "EmptyRange", "Conflict",
   "NonzeroConst", "NonzeroMul", "Cancel", "Roots", "UnitCancel",
   "Interval", "IntervalGroup", "ExactZero", "Reduce", "NonzeroInterval", "IntBound",
   "IntBoundGroup", "NoWrap", "OneHotSum",
   "Split", "Cases", "OneHotSelect", "OneHotLast"]

/-- The rules this checker checks, one list per file of Rules/. A rule of `allRules` that is
not here is rejected. -/
def rules : List Rule :=
  equalityRules ++ rangeRules ++ nonzeroRules ++ integerRules ++ caseRules

/-- An entry's rule's check, found by name. -/
def checkRule (c : Cert) (below : Nat → List Nat) (e : Entry) (prem : List Fact) :
    Except String Unit :=
  match rules.find? (·.name == e.rule) with
  | some r => r.check c below e prem
  | none =>
    if e.rule ∈ allRules then .error s!"rule not supported yet: {e.rule}"
    else .error s!"unknown rule: {e.rule}"

/-- An entry's status: accepted, with its fact and its rule, or rejected, with the first
entry that failed and why. -/
inductive Status where
  | ok (φ : Fact) (rule : String)
  | bad (entry : Nat) (why : String)

/-- What the checker knows after some of the entries: each one's status, and the leaves
each one rests on. -/
structure State where
  status : Std.HashMap Nat Status := {}
  leaves : Std.HashMap Nat (List Nat) := {}

/-- The facts of the premises `qs`, in order, if each is an earlier accepted entry. -/
def premiseFacts (S : State) (id : Nat) : List Nat → Except (Nat × String) (List Fact)
  | [] => .ok []
  | q :: qs =>
    match S.status[q]? with
    | some (.ok φ _) =>
      match premiseFacts S id qs with
      | .ok φs => .ok (φ :: φs)
      | .error err => .error err
    | some (.bad j why) => .error (j, why)
    | none => .error (id, s!"premise {q} is not an earlier entry")

/-- A leaf's status: accepted, but for a Hole, or a leaf with premises. -/
def leafStatus (e : Entry) : Status :=
  if e.rule == "Hole" then
    .bad e.id s!"a Hole: a step whose rule does not record itself yet ({e.data.getObjValD "site"})"
  else if e.premises.isEmpty then .ok e.fact e.rule
  else .bad e.id "a leaf has premises"

/-- An entry's status, given the earlier entries' (`S`). -/
def entryStatus (c : Cert) (S : State) (e : Entry) : Status :=
  if isLeaf e.rule then leafStatus e
  else
    match premiseFacts S e.id e.premises with
    | .error (j, why) => .bad j why
    | .ok prem =>
      match checkRule c (fun q => S.leaves[q]?.getD []) e prem with
      | .ok () => .ok e.fact e.rule
      | .error why => .bad e.id why

/-- Read one more entry. -/
def step (c : Cert) (S : State) (e : Entry) : State where
  status := S.status.insert e.id (entryStatus c S e)
  leaves := S.leaves.insert e.id (e.restsOn fun q => S.leaves[q]?.getD [])

/-- The state after every entry. -/
def Cert.state (c : Cert) : State := c.entries.foldl (step c) {}

/-- Leaf l is an accepted Input or Def entry. -/
def inputOrDef (S : State) (l : Nat) : Bool :=
  match S.status[l]? with
  | some (.ok _ rule) => rule == "Input" || rule == "Def"
  | _ => false

/-- What became of an answer. -/
inductive Outcome where
  | ok
  | rejected (entry : Option Nat) (why : String)
  | unknown

def Outcome.passes : Outcome → Bool
  | .rejected _ _ => false
  | _ => true

/-- An answer's outcome. Unknown answers have nothing to check. -/
def checkAnswer (S : State) (a : Answer) : Outcome :=
  if !a.implied then .unknown
  else
    match a.proof with
    | none => .rejected none "implied, but with no proof"
    | some i =>
      match S.status[i]? with
      | none => .rejected (some i) "no entry has this id"
      | some (.bad j why) => .rejected (some j) why
      | some (.ok _ _) =>
        match (S.leaves[i]?.getD []).find? (fun l => !inputOrDef S l) with
        | some l => .rejected (some l) "the proof rests on this leaf, which is not Input or Def"
        | none => .ok

/-- Entry ids increase along the list. -/
def idsIncrease : List Entry → Bool
  | a :: b :: es => a.id < b.id && idsIncrease (b :: es)
  | _ => true

/-- No inverse's polynomial mentions an inverse variable. -/
def inversesPlain (c : Cert) : Bool :=
  c.inverses.all fun id => (Poly.vars id.2).all fun x => (c.inverses.lookup x).isNone

/-- The checks on the whole certificate, before any entry. -/
def Cert.wellFormed (c : Cert) : Except String Unit :=
  if !(2 < c.p && c.p.minFac == c.p) then .error s!"p = {c.p} is not a prime above 2"
  else if !idsIncrease c.entries then .error "entry ids do not increase"
  else if !inversesPlain c then .error "an inverse's polynomial mentions an inverse variable"
  else .ok ()

/-- Each answer with its outcome, or why the certificate as a whole is rejected. -/
def Cert.outcomes (c : Cert) : Except String (List (Answer × Outcome)) :=
  match c.wellFormed with
  | .error why => .error why
  | .ok () =>
    let S := c.state
    .ok (c.answers.map fun a => (a, checkAnswer S a))

/-- The checker: the certificate is well formed and every implied answer passes. -/
def check (c : Cert) : Bool :=
  match c.outcomes with
  | .ok os => os.all (·.2.passes)
  | .error _ => false

end Certificates
