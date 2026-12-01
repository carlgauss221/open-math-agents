import Erdos1052Z11NearElevenLink1138OfChecks
import Erdos1052Z11NearElevenLink1138RCoverage
import Erdos1052Z11NearElevenLink1138XChecks

namespace OMA.Erdos1052Z11NearElevenLink1138

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkFactors)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- In the saturated close-profile tail, the complete small successor
shapes exclude a small divisor of the eleven seed at exponent 1138. -/
theorem near_eleven_link_not_dvd_at_1138 {b a k j r x : ℕ} {F H : Finset ℕ}
    (hb : b ∈ partners)
    (ha : 1 ≤ a) (hr : r + 1 = 2 ^ a * 11 ^ k * ∏ p ∈ F, p) (hF : NearLinkFactors b F)
    (hx : x + 1 = 2 * 11 ^ j * r * ∏ p ∈ H, p) (hH : NearLinkFactors b H)
    (hrLo : 58922351164924629223 ≤ r) (hrHi : r + 1 ≤ ((10 : ℕ) ^ 45 + 1) / 2 + 1)
    (hxHi : x + 1 ≤ (10 : ℕ) ^ 45 + 1) (hOrder : 4 * 569 ∣ x - 1) :
    ¬ x ∣ 1 + (11 : ℕ) ^ 1138 := by
  have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hbCases with rfl | rfl
  · exact near_eleven_link_not_dvd_at_1138_of_checks
      firstCore_covered firstSingle_covered firstDouble_covered first_eleven_parts_checked
      first_eleven_x_checked hb ha hr hF hx hH hrLo hrHi hxHi hOrder
  · exact near_eleven_link_not_dvd_at_1138_of_checks
      secondCore_covered secondSingle_covered secondDouble_covered second_eleven_parts_checked
      second_eleven_x_checked hb ha hr hF hx hH hrLo hrHi hxHi hOrder

#print axioms near_eleven_link_not_dvd_at_1138

end OMA.Erdos1052Z11NearElevenLink1138
