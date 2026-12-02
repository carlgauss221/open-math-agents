import Erdos1052Z11N3ThreeTailConstants
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11N3ThreeTailConstants

open private exponent_lt_of_tail_bound from Erdos1052Z11N3ThreeTailConstants

set_option exponentiation.threshold 4100

/-- At most three small eleven factors and the sharper small-exterior
product bound give this upper limit for the remaining eleven exponent. -/
theorem eleven_le_2210_of_factored_three_tail {e w D s : Nat}
    (he : e % 4 = 2) (hW : w ≤ 2899) (hD : D ≤ 10 ^ 646) (hs : s ≤ 10 ^ 135)
    (h : (11 : Nat) ^ e ≤ 1476 * 2 ^ (w + 2) * D ^ 2 * s) : e ≤ 2210 := by
  have hCap := exponent_lt_of_tail_bound (cap := 2214) hW hD hs h (by decide +kernel)
  omega

#print axioms eleven_le_2210_of_factored_three_tail

end OMA.Erdos1052Z11N3ThreeTailConstants
