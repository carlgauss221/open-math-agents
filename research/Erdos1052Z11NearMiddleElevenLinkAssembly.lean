import Erdos1052Z11NearMiddleElevenLinkDestination
import Erdos1052Z11NearMiddleElevenLinkSoundness
import Erdos1052Z11NearElevenLink1138Parts

namespace OMA.Erdos1052Z11NearMiddleElevenLinkChecks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearFourPairLinkChecks
  (NearLinkFactors nearLinkFloor nearLinkLowCap nearLinkCap nearLinkXCap nearLinkEarlierValues
    near_link_product_pos near_link_check_of_contains)
open OMA.Erdos1052Z11NearElevenLink1138
  (elevenParts nearElevenRCap elevenRCoreCheck elevenRSingleCheck elevenRDoubleCheck
    elevenRShortEarlier eleven_r_odd_part_of_checked)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

/-- A check of the shared predecessor tree and its product cover suffices for both eleven seeds. -/
theorem near_middle_eleven_link_not_dvd_of_checks {b t a k j r x : ℕ} {F H : Finset ℕ}
    (hb : b ∈ partners) (ht : t = 607 ∨ t = 647)
    (hTree : (elevenParts b).check (middleCheck b) = true)
    (hCore : elevenRCoreCheck b (elevenParts b).contains = true)
    (hSingle : nearLinkEarlierValues.all (elevenRSingleCheck b (elevenParts b).contains) = true)
    (hDouble : elevenRShortEarlier.all (elevenRDoubleCheck (elevenParts b).contains) = true)
    (ha : 1 ≤ a) (hr : r + 1 = 2 ^ a * 11 ^ k * ∏ p ∈ F, p) (hF : NearLinkFactors b F)
    (hx : x + 1 = 2 * 11 ^ j * r * ∏ p ∈ H, p) (hH : NearLinkFactors b H)
    (hrLo : 58922351164924629223 ≤ r) (hrHi : r + 1 ≤ ((10 : ℕ) ^ 45 + 1) / 2 + 1)
    (hxHi : x + 1 ≤ (10 : ℕ) ^ 45 + 1) (hOrder : 4 * t ∣ x - 1) :
    ¬ x ∣ 1 + (11 : ℕ) ^ (2 * t) := by
  let d := 11 ^ k * ∏ p ∈ F, p
  let c := 11 ^ j * ∏ p ∈ H, p
  have hDEq : r + 1 = 2 ^ a * d := by simpa only [d, Nat.mul_assoc] using hr
  have hCEq : x + 1 = 2 * r * c := by
    rw [hx]
    dsimp only [c]
    ac_rfl
  have hdPos : 0 < d := Nat.mul_pos (by positivity) (near_link_product_pos hb hF)
  have hcPos : 0 < c := Nat.mul_pos (by positivity) (near_link_product_pos hb hH)
  have hdCap : d ≤ nearElevenRCap := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr
    rw [Nat.mul_comm d]
    exact (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) ha)).trans (hDEq ▸ hrHi)
  have hcCap : c ≤ nearLinkXCap := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2 * nearLinkFloor)).mpr
    rw [Nat.mul_comm c]
    exact (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 hrLo)).trans (hCEq ▸ hxHi)
  have hdMem : (elevenParts b).contains d = true :=
    eleven_r_odd_part_of_checked hb hF hdCap hCore hSingle hDouble
  have hCheck := near_link_check_of_contains hTree hdMem
  obtain ⟨row, hRow, hValue, hInv607, hInv647⟩ := middle_coefficient_of_shape hb hH hcCap
  exact near_middle_check_not_dvd ht hCheck (middle_coefficients_ordered hb) hRow hValue hInv607 hInv647
    hdPos hcPos ha hDEq hrLo hrHi hCEq hxHi hOrder

#print axioms near_middle_eleven_link_not_dvd_of_checks

end OMA.Erdos1052Z11NearMiddleElevenLinkChecks
