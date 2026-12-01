import Erdos1052Z11NearMiddleElevenLinkAssembly
import Erdos1052Z11NearMiddleElevenLinkNumeric
import Erdos1052Z11NearElevenLink1138RCoverage

namespace OMA.Erdos1052Z11NearMiddleElevenLinkChecks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkFactors)
open OMA.Erdos1052Z11NearElevenLink1138
  (firstCore_covered firstSingle_covered firstDouble_covered
    secondCore_covered secondSingle_covered secondDouble_covered)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

/-- At eleven exponents 1214 and 1294, neither raw seed admits a divisor
whose successor has the indicated form with a small predecessor. -/
theorem near_middle_eleven_link_not_dvd {b t a k j r x : ℕ} {F H : Finset ℕ}
    (hb : b ∈ partners) (ht : t = 607 ∨ t = 647)
    (ha : 1 ≤ a) (hr : r + 1 = 2 ^ a * 11 ^ k * ∏ p ∈ F, p) (hF : NearLinkFactors b F)
    (hx : x + 1 = 2 * 11 ^ j * r * ∏ p ∈ H, p) (hH : NearLinkFactors b H)
    (hrLo : 58922351164924629223 ≤ r) (hrHi : r + 1 ≤ ((10 : ℕ) ^ 45 + 1) / 2 + 1)
    (hxHi : x + 1 ≤ (10 : ℕ) ^ 45 + 1) (hOrder : 4 * t ∣ x - 1) :
    ¬ x ∣ 1 + (11 : ℕ) ^ (2 * t) := by
  have hPartners : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hPartners with rfl | rfl
  · exact near_middle_eleven_link_not_dvd_of_checks hb ht first_middle_parts_checked
      firstCore_covered firstSingle_covered firstDouble_covered ha hr hF hx hH hrLo hrHi hxHi hOrder
  · exact near_middle_eleven_link_not_dvd_of_checks hb ht second_middle_parts_checked
      secondCore_covered secondSingle_covered secondDouble_covered ha hr hF hx hH hrLo hrHi hxHi hOrder

#print axioms near_middle_eleven_link_not_dvd

end OMA.Erdos1052Z11NearMiddleElevenLinkChecks
