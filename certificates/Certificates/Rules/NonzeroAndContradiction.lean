/-
A5's rules, on disjunction and contradiction, and A6's, on nonzero polynomials. Their data,
as certificate.py's docstring gives it:
- AnyOf: "i", the index of the option whose facts the premises are, in its order.
- ExFalso, EmptySet, EmptyRange, Conflict: none. Conflict reads e ≠ 0, then e = 0.
- NonzeroConst: none.
- NonzeroMul: none. The conclusion's polynomial is the product of the premises'.
- Cancel: none. The first premise's polynomial is the conclusion's times the second's.
- Roots: "c" and "factors": [[a, b], ...], the premise's polynomial being c times the
  product of the a·x + b.
- UnitCancel: "inverses": [i, ...], the variable whose inverse each d ≠ 0 premise's
  polynomial d is, in order, and "cofactors": [h, ...], one per d: with q the conclusion's
  polynomial and q' the last premise's, (∏ d)·q − q' = Σ h·(d·i − 1).

Each rule is a `LocalRule` (Rule.lean), added to `nonzeroRules` as `r.toRule`. A helper
only these rules use goes in the namespace `Certificates.Nonzero`, so that its name meets
no other family's.
-/
import Certificates.Rule
import Certificates.Facts
import Certificates.Data
import Certificates.Lemmas

namespace Certificates

/-- The rules of this file. -/
def nonzeroRules : List Rule := []

end Certificates
