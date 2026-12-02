import Erdos1052Z11N3ThreeTailConstants
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11N3ThreeTailConstants

open private exponent_lt_of_tail_bound from Erdos1052Z11N3ThreeTailConstants

set_option exponentiation.threshold 4100

/-- Once the last binary valuation is below 4008, the three remaining
denominators give this smaller eleven exponent window. -/
theorem eleven_le_2982_of_factored_three_tail {e w D s : Nat}
    (he : e % 4 = 2) (hW : w ≤ 4007) (hD : D ≤ 10 ^ 697) (hs : s ≤ 10 ^ 503)
    (h : (11 : Nat) ^ e ≤ 1476 * 2 ^ (w + 2) * D ^ 2 * s) : e ≤ 2982 := by
  have hCap := exponent_lt_of_tail_bound (cap := 2986) hW hD hs h (by decide +kernel)
  omega

#print axioms eleven_le_2982_of_factored_three_tail

end OMA.Erdos1052Z11N3ThreeTailConstants
