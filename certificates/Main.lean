/-
`lake exe check-cert FILE.json`: check a certificate and print each answer's outcome. It
exits with 0 when `check` accepts the certificate, which by `check_sound` means that the
certificate means what Semantics.lean says; with 1 when an implied answer is rejected or the
certificate as a whole is; with 2 when the file cannot be read.

`lake exe check-cert --steps FILE.json` checks each step alone instead, taking its
premises' facts as given, and prints one line per entry. It is a test of the rules' checks
on every entry, not a check of the certificate: it proves nothing.
-/
import Certificates

open Certificates

def describe (c : Cert) : Outcome → String
  | .ok => "OK"
  | .unknown => "unknown: no proof to check"
  | .rejected none why => s!"REJECTED: {why}"
  | .rejected (some i) why =>
    let rule := match c.entry? i with
      | some e => s!" ({e.rule})"
      | none => ""
    s!"REJECTED at entry {i}{rule}: {why}"

/-- Each entry's step, checked alone: its premises' facts are read from the certificate. -/
def steps (c : Cert) : List String :=
  let leaves := c.leaves
  c.entries.map fun e =>
    let what :=
      if isLeaf e.rule then "leaf"
      else match e.premises.mapM (fun q => (c.entry? q).map (·.fact)) with
        | none => "a premise is not an entry"
        | some prem =>
          match checkRule c (fun q => leaves[q]?.getD []) e prem with
          | .ok () => "ok"
          | .error why => why
    s!"{e.id} {e.rule}: {what}"

def readCert (path : String) : IO (Except String Cert) := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .ok text => return Parse.parseCertString text
  | .error e => return .error (toString e)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--steps", path] =>
    match ← readCert path with
    | .error why =>
      IO.eprintln s!"{path}: cannot read the certificate: {why}"
      return 2
    | .ok c =>
      for line in steps c do IO.println line
      return 0
  | [path] =>
    match ← readCert path with
    | .error why =>
      IO.eprintln s!"{path}: cannot read the certificate: {why}"
      return 2
    | .ok c =>
      match c.outcomes with
      | .error why =>
        IO.println s!"certificate REJECTED: {why}"
        return 1
      | .ok os =>
        for (a, o) in os do
          IO.println s!"{a.name}: {describe c o}"
        -- The same test as `check c`, read from the outcomes already found.
        return if os.all (·.2.passes) then 0 else 1
  | _ =>
    IO.eprintln "usage: check-cert [--steps] FILE.json"
    return 2
