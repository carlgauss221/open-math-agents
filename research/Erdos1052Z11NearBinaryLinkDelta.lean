import Erdos1052Z11NearBinaryLinkDeltaSoundness
import Erdos1052Z11NearBinaryLinkDeltaFirstChecks
import Erdos1052Z11NearBinaryLinkDeltaSecondChecks

namespace OMA.Erdos1052Z11NearBinaryLinkDelta

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkFactors)
open OMA.Erdos1052Z11NearElevenLink1138 (elevenParts)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem binary_link_delta_parts_checked {b : ℕ} (hb : b ∈ partners) :
    binaryLinkDeltaPartsCheck b (elevenParts b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact binary_link_delta_first_checked
  · exact binary_link_delta_second_checked

/-- These two binary indices have no small seed divisor of the given
successor shape when the predecessor has weight at least thirty. -/
theorem near_binary_link_not_dvd_of_weight_ge_30 {b s a k j r x : ℕ} {F H : Finset ℕ}
    (hb : b ∈ partners) (hs : s = 2657 ∨ s = 2659)
    (ha : 30 ≤ a) (hr : r + 1 = 2 ^ a * 11 ^ k * ∏ p ∈ F, p) (hF : NearLinkFactors b F)
    (hx : x + 1 = 2 * 11 ^ j * r * ∏ p ∈ H, p) (hH : NearLinkFactors b H)
    (hrLo : 58922351164924629223 ≤ r) (hrHi : r + 1 ≤ ((10 : ℕ) ^ 45 + 1) / 2 + 1)
    (hxHi : x + 1 ≤ (10 : ℕ) ^ 45 + 1) (hOrder : 4 * s ∣ x - 1) :
    ¬ x ∣ 2 ^ (2 * s) + 1 :=
  near_binary_link_not_dvd_of_weight_ge_30_of_checks
    (fun _ hb => binary_link_delta_parts_checked hb) hb hs ha hr hF hx hH hrLo hrHi hxHi hOrder

#print axioms near_binary_link_not_dvd_of_weight_ge_30

end OMA.Erdos1052Z11NearBinaryLinkDelta
