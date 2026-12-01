import Erdos1052Z11NearBinaryLinkDeltaTree
import Erdos1052Z11NearFourPairLinkChecks
import Erdos1052Z11NearElevenLink1138RCoverage

namespace OMA.Erdos1052Z11NearBinaryLinkDelta

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearFourPairLinkChecks
  (NearLinkFactors NearLinkRow nearLinkRows nearFourPairLinkIndices nearLinkFloor nearLinkLowCap
    nearLinkCap nearLinkXCap near_link_product_pos near_link_x_part_checked
    near_link_check_row_not_dvd near_four_pair_link_not_dvd)
open OMA.Erdos1052Z11NearElevenLink1138
  (elevenParts nearElevenRCap eleven_r_odd_part_of_checked firstCore_covered firstSingle_covered
    firstDouble_covered secondCore_covered secondSingle_covered secondDouble_covered)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 6000

private theorem partner_cases {b : ℕ} (hb : b ∈ partners) :
    b = 57541523965341613 ∨ b = 57541523968855453 := by
  simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb

private theorem binary_link_delta_row {b s : ℕ} (hb : b ∈ partners) (hs : s = 2657 ∨ s = 2659) :
    ∃ row ∈ binaryLinkDeltaRows b, row.base = 2 ∧ row.index = s := by
  have hRows : (binaryLinkDeltaRows b).map (fun row => (row.base, row.index)) =
      [(2,2657),(2,2659)] := by
    rcases partner_cases hb with rfl | rfl <;> decide +kernel
  have hMem : (2,s) ∈ [(2,2657),(2,2659)] := by
    rcases hs with rfl | rfl <;> decide
  rw [← hRows] at hMem
  obtain ⟨row, hRow, hEq⟩ := List.mem_map.mp hMem
  exact ⟨row, hRow, Prod.mk.inj hEq⟩

private theorem binary_link_delta_predecessor_check {b d a r : ℕ}
    (hCheck : binaryLinkDeltaCheck b d = true) (hdPos : 0 < d)
    (ha : 30 ≤ a) (haHi : a < 50) (hr : r + 1 = 2 ^ a * d)
    (hrLo : nearLinkFloor ≤ r) (hrHi : r + 1 ≤ nearLinkLowCap) :
    (binaryLinkDeltaRows b).all (fun row => row.checkPredecessor r) = true := by
  have hPow : (2 : ℕ) ^ a ≤ nearLinkLowCap / d := (Nat.le_div_iff_mul_le hdPos).mpr (hr ▸ hrHi)
  have hPos : 0 < nearLinkLowCap / d := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hPow
  have hLog := (Nat.le_log2 hPos.ne').mpr hPow
  have hHi : a < min 50 ((nearLinkLowCap / d).log2 + 1) := lt_min haHi (Nat.lt_succ_of_le hLog)
  have haMem : a ∈ List.range' 30 (min 50 ((nearLinkLowCap / d).log2 + 1) - 30) :=
    List.mem_range'.mpr ⟨a - 30, by omega, by omega⟩
  have hRow := List.all_eq_true.mp hCheck a haMem
  have hrEq : (2 : ℕ) ^ a * d - 1 = r := by omega
  simpa only [hrEq, if_pos hrLo] using hRow

private theorem binary_link_odd_part_mem {b k : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : NearLinkFactors b F)
    (hCap : 11 ^ k * (∏ p ∈ F, p) ≤ nearElevenRCap) :
    (elevenParts b).contains (11 ^ k * (∏ p ∈ F, p)) = true := by
  rcases partner_cases hb with rfl | rfl
  · exact eleven_r_odd_part_of_checked hb hF hCap firstCore_covered firstSingle_covered firstDouble_covered
  · exact eleven_r_odd_part_of_checked hb hF hCap secondCore_covered secondSingle_covered secondDouble_covered

theorem near_binary_link_not_dvd_of_weight_ge_30_of_checks {b s a k j r x : ℕ} {F H : Finset ℕ}
    (hChecked : ∀ b ∈ partners, binaryLinkDeltaPartsCheck b (elevenParts b) = true)
    (hb : b ∈ partners) (hs : s = 2657 ∨ s = 2659)
    (ha : 30 ≤ a) (hr : r + 1 = 2 ^ a * 11 ^ k * ∏ p ∈ F, p) (hF : NearLinkFactors b F)
    (hx : x + 1 = 2 * 11 ^ j * r * ∏ p ∈ H, p) (hH : NearLinkFactors b H)
    (hrLo : 58922351164924629223 ≤ r) (hrHi : r + 1 ≤ ((10 : ℕ) ^ 45 + 1) / 2 + 1)
    (hxHi : x + 1 ≤ (10 : ℕ) ^ 45 + 1) (hOrder : 4 * s ∣ x - 1) :
    ¬ x ∣ 2 ^ (2 * s) + 1 := by
  by_cases haHigh : 50 ≤ a
  · have hIndex : (2,s) ∈ nearFourPairLinkIndices := by
      rcases hs with rfl | rfl <;> decide
    simpa only [Nat.add_comm 1] using
      near_four_pair_link_not_dvd hb hIndex haHigh hr hF hx hH hrLo hrHi hxHi hOrder
  have haLt : a < 50 := Nat.lt_of_not_ge haHigh
  let d := 11 ^ k * ∏ p ∈ F, p
  let c := 11 ^ j * ∏ p ∈ H, p
  have hDEq : r + 1 = 2 ^ a * d := by simpa only [d, Nat.mul_assoc] using hr
  have hCEq : x + 1 = 2 * r * c := by
    rw [hx]
    dsimp only [c]
    ac_rfl
  have hdPos : 0 < d := Nat.mul_pos (by positivity) (near_link_product_pos hb hF)
  have hcPos : 0 < c := Nat.mul_pos (by positivity) (near_link_product_pos hb hH)
  have hdCap : d ≤ binaryLinkDeltaOddPartCap := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ) ^ 30)).mpr
    rw [Nat.mul_comm d]
    exact (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) ha)).trans (hDEq ▸ hrHi)
  have hcCap : c ≤ nearLinkXCap := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2 * nearLinkFloor)).mpr
    rw [Nat.mul_comm c]
    exact (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 hrLo)).trans (hCEq ▸ hxHi)
  have hdContains : (elevenParts b).contains d = true :=
    binary_link_odd_part_mem hb hF (hdCap.trans (by decide +kernel))
  have hTest : binaryLinkDeltaCheck b d = true :=
    bounded_link_parts_check_of_contains (hChecked b hb) hdContains hdCap
  have hRCheck := binary_link_delta_predecessor_check hTest hdPos ha haLt hDEq hrLo hrHi
  obtain ⟨row, hRow, hBase, hIndex⟩ := binary_link_delta_row hb hs
  have hRowWhole : row ∈ nearLinkRows b := List.mem_of_mem_take hRow
  have hCov := near_link_x_part_checked hb hH hRowWhole hcCap
  have ht : 1 < row.index := by rw [hIndex]; omega
  have hxSmall : x < nearLinkCap := Nat.lt_of_succ_le hxHi
  have hxPos : 1 ≤ x := by
    have hRC : 0 < r * c := Nat.mul_pos (by omega) hcPos
    rw [Nat.mul_assoc] at hCEq
    omega
  have hOrder' : 4 * row.index ∣ x - 1 := by simpa only [hIndex] using hOrder
  have hNot :=
    near_link_check_row_not_dvd (List.all_eq_true.mp hRCheck row hRow) hCov ht hxPos hxSmall hCEq hOrder'
  simpa only [hBase, hIndex, Nat.add_comm 1] using hNot

#print axioms near_binary_link_not_dvd_of_weight_ge_30_of_checks

end OMA.Erdos1052Z11NearBinaryLinkDelta
