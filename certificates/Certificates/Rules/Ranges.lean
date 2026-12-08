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
-/
import Certificates.Rule
import Certificates.Facts
import Certificates.Data
import Certificates.Lemmas

namespace Certificates

/-- The rules of this file. -/
def rangeRules : List Rule := []

end Certificates
