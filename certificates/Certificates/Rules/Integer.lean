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
-/
import Certificates.Rule
import Certificates.Facts
import Certificates.Data
import Certificates.Lemmas

namespace Certificates

/-- The rules of this file. -/
def integerRules : List Rule := []

end Certificates
