import Erdos1052Z11NearElevenLink1138Products
import Erdos1052Z11NearElevenLink1138Soundness
import Erdos1052Z11NearFourPairLinkSoundness
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenLink1138

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearFourPairLinkChecks
  (NearLinkFactors NearLinkParts nearLinkFloor nearLinkCap nearLinkLowCap nearLinkXCap
    nearLinkEarlierValues near_link_product_pos near_link_check_of_contains)
open private product_mod_one_of_order from Erdos1052Z11NearElevenLink1138Soundness

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem near_eleven_link_not_dvd_at_1138_of_checks {b a k j r x : ℕ} {F H : Finset ℕ}
    {parts : NearLinkParts}
    (hCore : elevenRCoreCheck b parts.contains = true)
    (hSingle : nearLinkEarlierValues.all (elevenRSingleCheck b parts.contains) = true)
    (hDouble : elevenRShortEarlier.all (elevenRDoubleCheck parts.contains) = true)
    (hParts : parts.check (nearElevenCheckOddPart (elevenCoefficients b)) = true)
    (hX : elevenXCheck b = true)
    (hb : b ∈ partners)
    (ha : 1 ≤ a) (hr : r + 1 = 2 ^ a * 11 ^ k * ∏ p ∈ F, p) (hF : NearLinkFactors b F)
    (hx : x + 1 = 2 * 11 ^ j * r * ∏ p ∈ H, p) (hH : NearLinkFactors b H)
    (hrLo : 58922351164924629223 ≤ r) (hrHi : r + 1 ≤ ((10 : ℕ) ^ 45 + 1) / 2 + 1)
    (hxHi : x + 1 ≤ (10 : ℕ) ^ 45 + 1) (hOrder : 4 * 569 ∣ x - 1) :
    ¬ x ∣ 1 + (11 : ℕ) ^ 1138 := by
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
  have hxPos : 1 ≤ x := by
    have hRC : 0 < r * c := Nat.mul_pos (by omega) hcPos
    rw [Nat.mul_assoc] at hCEq
    omega
  have hC0 : c % 569 ≠ 0 := by
    intro hz
    have hEq : (r * c) % 569 = 1 % 569 := product_mod_one_of_order hxPos hCEq hOrder
    rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod] at hEq
    exact (by decide : (0 : ℕ) ≠ 1 % 569) hEq
  obtain ⟨ci, hci, hInv⟩ := eleven_x_coefficient_of_check hb hH hcCap hC0 hX
  have hdContains := eleven_r_odd_part_of_checked hb hF hdCap hCore hSingle hDouble
  have hdCheck := near_link_check_of_contains hParts hdContains
  exact near_eleven_check_not_dvd hdCheck (eleven_coefficients_ordered hb) hci hInv
    hdPos hcPos ha hDEq hrLo hrHi hCEq hxHi hOrder

#print axioms near_eleven_link_not_dvd_at_1138_of_checks

end OMA.Erdos1052Z11NearElevenLink1138
