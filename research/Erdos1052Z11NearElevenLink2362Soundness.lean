import Erdos1052Z11NearElevenLink2362Kernel
import Erdos1052Z11NearBinaryLinkDeltaTree
import Erdos1052Z11NearElevenLink1138RCoverage

namespace OMA.Erdos1052Z11NearElevenLink2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearBinaryLinkDelta (boundedLinkPartsCheck bounded_link_parts_check_of_contains)
open OMA.Erdos1052Z11NearFourPairLinkChecks
  (NearLinkFactors nearLinkCap nearLinkLowCap near_link_product_pos)
open OMA.Erdos1052Z11NearElevenLink1138
  (elevenParts nearElevenRCap eleven_r_odd_part_of_checked firstCore_covered firstSingle_covered
    firstDouble_covered secondCore_covered secondSingle_covered secondDouble_covered)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 6000

private theorem eleven_link_part_mem {b k : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : NearLinkFactors b F)
    (hCap : 11 ^ k * (∏ p ∈ F, p) ≤ nearEleven2362PartCap) :
    (elevenParts b).contains (11 ^ k * (∏ p ∈ F, p)) = true := by
  have hOldCap : 11 ^ k * (∏ p ∈ F, p) ≤ nearElevenRCap := hCap.trans (by decide +kernel)
  have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hbCases with rfl | rfl
  · exact eleven_r_odd_part_of_checked hb hF hOldCap firstCore_covered firstSingle_covered firstDouble_covered
  · exact eleven_r_odd_part_of_checked hb hF hOldCap secondCore_covered secondSingle_covered secondDouble_covered

private theorem destination_cap_eq :
    nearLinkCap / (2 * ((2 : ℕ) ^ 88 - 1)) = nearEleven2362PartCap := by
  decide +kernel

theorem near_eleven_link_not_dvd_at_2362_of_checks {b a k j r x : ℕ} {F H : Finset ℕ}
    (hChecked : nearEleven2362TreeCheck (elevenParts b) = true)
    (hb : b ∈ partners)
    (ha : 88 ≤ a) (hr : r + 1 = 2 ^ a * 11 ^ k * ∏ p ∈ F, p) (hF : NearLinkFactors b F)
    (hx : x + 1 = 2 * 11 ^ j * r * ∏ p ∈ H, p) (hH : NearLinkFactors b H)
    (hrLo : 58922351164924629223 ≤ r) (hrHi : r + 1 ≤ ((10 : ℕ) ^ 45 + 1) / 2 + 1)
    (hxHi : x + 1 ≤ (10 : ℕ) ^ 45 + 1) (hOrder : 4 * 1181 ∣ x - 1) :
    ¬ x ∣ 1 + (11 : ℕ) ^ 2362 := by
  let d := 11 ^ k * ∏ p ∈ F, p
  let c := 11 ^ j * ∏ p ∈ H, p
  have hDEq : r + 1 = 2 ^ a * d := by simpa only [d, Nat.mul_assoc] using hr
  have hCEq : x + 1 = 2 * r * c := by
    rw [hx]
    dsimp only [c]
    ac_rfl
  have hdPos : 0 < d := Nat.mul_pos (by positivity) (near_link_product_pos hb hF)
  have hdCap : d ≤ nearEleven2362PartCap := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ) ^ 88)).mpr
    rw [Nat.mul_comm d]
    exact (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) ha)).trans (hDEq ▸ hrHi)
  have hrMin : (2 : ℕ) ^ 88 - 1 ≤ r := by
    have h := calc
      (2 : ℕ) ^ 88 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
      _ ≤ 2 ^ a * d := Nat.le_mul_of_pos_right _ hdPos
      _ = r + 1 := hDEq.symm
    omega
  have hcCap : c ≤ nearEleven2362PartCap := by
    rw [← destination_cap_eq]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2 * ((2 : ℕ) ^ 88 - 1))).mpr
    rw [Nat.mul_comm c]
    exact (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 hrMin)).trans (hCEq ▸ hxHi)
  have hcFit : c ≤ nearLinkCap / (2 * r) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * r)).mpr
    rw [Nat.mul_comm c, ← hCEq]
    exact hxHi
  have hdMem : (elevenParts b).contains d = true := eleven_link_part_mem hb hF hdCap
  have hcMem : (elevenParts b).contains c = true := eleven_link_part_mem hb hH hcCap
  have hD : nearEleven2362PredecessorCheck (elevenParts b) d = true :=
    bounded_link_parts_check_of_contains hChecked hdMem hdCap
  have hPow : (2 : ℕ) ^ a ≤ nearLinkLowCap / d :=
    (Nat.le_div_iff_mul_le hdPos).mpr (hDEq ▸ hrHi)
  have hPos : 0 < nearLinkLowCap / d := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hPow
  have hLog := (Nat.le_log2 hPos.ne').mpr hPow
  have haMem : a ∈ List.range' 88 ((nearLinkLowCap / d).log2 + 1 - 88) :=
    List.mem_range'.mpr ⟨a - 88, by omega, by omega⟩
  have hrEq : (2 : ℕ) ^ a * d - 1 = r := by omega
  have hRCheck : boundedLinkPartsCheck (nearLinkCap / (2 * r))
      (nearEleven2362DestinationCheck r) (elevenParts b) = true := by
    unfold nearEleven2362PredecessorCheck at hD
    simpa only [hrEq] using List.all_eq_true.mp hD a haMem
  have hXCheck := bounded_link_parts_check_of_contains hRCheck hcMem hcFit
  have hxEq : 2 * r * c - 1 = x := by omega
  have hMod : (x - 1) % (4 * 1181) = 0 := Nat.dvd_iff_mod_eq_zero.mp hOrder
  have hRem : (1 + (11 : ℕ) ^ 2362) % x ≠ 0 := by
    apply of_decide_eq_true
    simpa only [nearEleven2362DestinationCheck, hxEq, if_pos hMod] using hXCheck
  exact fun hDvd => hRem (Nat.dvd_iff_mod_eq_zero.mp hDvd)

#print axioms near_eleven_link_not_dvd_at_2362_of_checks

end OMA.Erdos1052Z11NearElevenLink2362
