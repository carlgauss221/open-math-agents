import Erdos1052Z11NearElevenLink2362Soundness
import Erdos1052Z11NearElevenLink2362FirstChecks
import Erdos1052Z11NearElevenLink2362SecondChecks

namespace OMA.Erdos1052Z11NearElevenLink2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkFactors)
open OMA.Erdos1052Z11NearElevenLink1138 (elevenParts)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem near_eleven_2362_checked {b : ℕ} (hb : b ∈ partners) :
    nearEleven2362TreeCheck (elevenParts b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact near_eleven_2362_first_checked
  · exact near_eleven_2362_second_checked

/-- The order-compatible small successor links of weight at least 88 cannot divide this eleven seed. -/
theorem near_eleven_link_not_dvd_at_2362 {b a k j r x : ℕ} {F H : Finset ℕ}
    (hb : b ∈ partners)
    (ha : 88 ≤ a) (hr : r + 1 = 2 ^ a * 11 ^ k * ∏ p ∈ F, p) (hF : NearLinkFactors b F)
    (hx : x + 1 = 2 * 11 ^ j * r * ∏ p ∈ H, p) (hH : NearLinkFactors b H)
    (hrLo : 58922351164924629223 ≤ r) (hrHi : r + 1 ≤ ((10 : ℕ) ^ 45 + 1) / 2 + 1)
    (hxHi : x + 1 ≤ (10 : ℕ) ^ 45 + 1) (hOrder : 4 * 1181 ∣ x - 1) :
    ¬ x ∣ 1 + (11 : ℕ) ^ 2362 :=
  near_eleven_link_not_dvd_at_2362_of_checks (near_eleven_2362_checked hb)
    hb ha hr hF hx hH hrLo hrHi hxHi hOrder

#print axioms near_eleven_link_not_dvd_at_2362

end OMA.Erdos1052Z11NearElevenLink2362
