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

/-- The rules of this file. -/
def caseRules : List Rule := []

end Certificates
