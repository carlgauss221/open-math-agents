import Erdos1052Z11NearFourPairLinkCoverage
import Erdos1052Z11NearFourPairLinkNumericChecks
import Erdos1052Z11NearFourPairLinkSoundness

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 6000

/-- The four surviving seed indices exclude a small seed divisor with a
predecessor of binary successor weight at least fifty. -/
theorem near_four_pair_link_not_dvd {b base t a k j r x : ℕ} {F H : Finset ℕ}
    (hb : b ∈ partners) (hIdx : (base, t) ∈ nearFourPairLinkIndices)
    (ha : 50 ≤ a) (hr : r + 1 = 2 ^ a * 11 ^ k * ∏ p ∈ F, p) (hF : NearLinkFactors b F)
    (hx : x + 1 = 2 * 11 ^ j * r * ∏ p ∈ H, p) (hH : NearLinkFactors b H)
    (hrLo : 58922351164924629223 ≤ r) (hrHi : r + 1 ≤ ((10 : ℕ) ^ 45 + 1) / 2 + 1)
    (hxHi : x + 1 ≤ (10 : ℕ) ^ 45 + 1) (hOrder : 4 * t ∣ x - 1) :
    ¬ x ∣ 1 + base ^ (2 * t) := by
  let d := 11 ^ k * ∏ p ∈ F, p
  let c := 11 ^ j * ∏ p ∈ H, p
  have hDEq : r + 1 = 2 ^ a * d := by simpa only [d, Nat.mul_assoc] using hr
  have hCEq : x + 1 = 2 * r * c := by
    rw [hx]
    dsimp only [c]
    ac_rfl
  have hdPos : 0 < d := Nat.mul_pos (by positivity) (near_link_product_pos hb hF)
  have hcPos : 0 < c := Nat.mul_pos (by positivity) (near_link_product_pos hb hH)
  have hdCap : d ≤ nearLinkRCap := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ) ^ 50)).mpr
    rw [Nat.mul_comm d]
    exact (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) ha)).trans (hDEq ▸ hrHi)
  have hcCap : c ≤ nearLinkXCap := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2 * nearLinkFloor)).mpr
    rw [Nat.mul_comm c]
    exact (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 hrLo)).trans (hCEq ▸ hxHi)
  have hParts : (nearLinkParts b).check (nearLinkCheckOddPart (nearLinkRows b)) = true := by
    have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
      simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
    rcases hbCases with rfl | rfl
    · exact firstParts_checked
    · exact secondParts_checked
  have hOddCheck := near_link_check_of_contains hParts (near_link_r_part_checked hb hF hdCap)
  have hRCheck := near_link_check_of_odd_part hOddCheck hdPos ha hDEq hrLo hrHi
  obtain ⟨row, hRow, hBase, hIndex⟩ := near_link_row_of_index hb hIdx
  have hCov := near_link_x_part_checked hb hH hRow hcCap
  have ht : 1 < row.index := by
    rw [hIndex]
    have h := (by decide +kernel : nearFourPairLinkIndices.all (fun q => decide (1 < q.2)) = true)
    exact of_decide_eq_true (List.all_eq_true.mp h (base,t) hIdx)
  have hxSmall : x < nearLinkCap := Nat.lt_of_succ_le hxHi
  have hxPos : 1 ≤ x := by
    have hRC : 0 < r * c := Nat.mul_pos (by omega) hcPos
    rw [Nat.mul_assoc] at hCEq
    omega
  have hOrder' : 4 * row.index ∣ x - 1 := by simpa only [hIndex] using hOrder
  have hNot := near_link_check_row_not_dvd (List.all_eq_true.mp hRCheck row hRow) hCov ht hxPos hxSmall hCEq hOrder'
  simpa only [hBase, hIndex] using hNot

#print axioms near_four_pair_link_not_dvd

end OMA.Erdos1052Z11NearFourPairLinkChecks
