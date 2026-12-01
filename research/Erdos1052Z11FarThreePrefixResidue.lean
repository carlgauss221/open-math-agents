import Erdos1052Z11FarThreeQuarterResidue

namespace OMA.Erdos1052Z11FarThreePrefixResidue

open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369 (elevenHalfPrimesBelow15369)
open OMA.Erdos1052Z11FarTightElevenDirectResidue (least_pos_correction_le_of_dvd_add)
open OMA.Erdos1052Z11FarThreeQuarterResidue (direct_supplier_correction_with_product_bound)

/-- The stronger binary weight permits the same modulus for every binary index. -/
theorem eleven_direct_supplier_correction_lt_14156 {m X y r : ℕ}
    (hm : 26530 ≤ m) (hX : 0 < X) (hCut : X < 2 ^ (m + 1790))
    (hy : y ∣ X) (hrLe : r + 1 ≤ y) (hrDvd : r ∣ y + 1)
    (hrWeight : 2 ^ (m - 12364) ∣ r + 1) :
    ∃ δ : ℕ, 0 < δ ∧ δ < 2 ^ 14156 ∧ 2 ^ 14166 ∣ X + δ := by
  have hWeightFixed : (2 : ℕ) ^ 14166 ∣ r + 1 :=
    (pow_dvd_pow 2 (show 14166 ≤ m - 12364 by omega)).trans hrWeight
  obtain ⟨δ, hδ, hδr, hDiv⟩ :=
    direct_supplier_correction_with_product_bound hX hy hrLe hrDvd hWeightFixed
  let d := m - 12365
  have hExp : d + 1 = m - 12364 := by dsimp only [d]; omega
  have hrSize : (2 : ℕ) ^ d * 2 ≤ r + 1 := by
    rw [← pow_succ, hExp]
    exact Nat.le_of_dvd (Nat.succ_pos r) hrWeight
  have hrHalf : (2 : ℕ) ^ d ≤ r := by
    have hPos : 0 < (2 : ℕ) ^ d := Nat.pow_pos Nat.zero_lt_two
    omega
  have hδBound : (2 : ℕ) ^ d * δ < 2 ^ d * 2 ^ 14156 := calc
    _ = δ * 2 ^ d := Nat.mul_comm _ _
    _ ≤ δ * r := Nat.mul_le_mul_left _ hrHalf
    _ ≤ 2 * X := hδr
    _ < 2 * 2 ^ (m + 1790) := Nat.mul_lt_mul_of_pos_left hCut Nat.zero_lt_two
    _ = 2 ^ (m + 1791) := (pow_succ' (2 : ℕ) (m + 1790)).symm
    _ = 2 ^ d * 2 ^ 14156 := by
      rw [← Nat.pow_add, show d + 14156 = m + 1791 by dsimp only [d]; omega]
  exact ⟨δ, hδ, Nat.lt_of_mul_lt_mul_left hδBound, hDiv⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 20000

private def elevenResidueWindow : List ℕ :=
  elevenHalfPrimesBelow15369.filter (fun t => decide (2707 ≤ t ∧ t ≤ 7249))

private def elevenResidueCheck (t : ℕ) : Bool :=
  let M : ℕ := 2 ^ 14166
  decide ((2 : ℕ) ^ 14156 ≤ M - (1 + 11 ^ (2 * t)) % M)

private def residueBlocks : List (List ℕ) :=
  ([0, 16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192] : List ℕ).map
    (fun i => (elevenResidueWindow.drop i).take 16)

private theorem residue_blocks_complete : residueBlocks.flatten = elevenResidueWindow := by
  decide +kernel

private theorem residue_blocks_checked : residueBlocks.all (fun ts => ts.all elevenResidueCheck) = true := by
  simp only [residueBlocks, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  repeat' apply And.intro
  all_goals decide +kernel

theorem far_three_prefix_eleven_window_length :
    (elevenHalfPrimesBelow15369.filter (fun t => decide (2707 ≤ t ∧ t ≤ 7249))).length = 200 := by
  decide +kernel

theorem far_three_prefix_eleven_residue_gap {t : ℕ}
    (ht : t ∈ elevenHalfPrimesBelow15369) (htLo : 2707 ≤ t) (htHi : t ≤ 7249) :
    (2 : ℕ) ^ 14156 ≤ 2 ^ 14166 - (1 + 11 ^ (2 * t)) % 2 ^ 14166 := by
  have hWindow : t ∈ elevenResidueWindow := List.mem_filter.mpr ⟨ht, decide_eq_true ⟨htLo, htHi⟩⟩
  have hAll : elevenResidueWindow.all elevenResidueCheck = true := by
    rw [← residue_blocks_complete, List.all_flatten]
    exact residue_blocks_checked
  exact of_decide_eq_true (List.all_eq_true.mp hAll t hWindow)

theorem no_far_three_prefix_eleven_direct_supplier {t m y r : ℕ}
    (ht : t ∈ elevenHalfPrimesBelow15369) (htLo : 2707 ≤ t) (htHi : t ≤ 7249)
    (hm : 26530 ≤ m) (hCut : 1 + 11 ^ (2 * t) < (2 : ℕ) ^ (m + 1790))
    (hy : y ∣ 1 + 11 ^ (2 * t)) (hrLe : r + 1 ≤ y) (hrDvd : r ∣ y + 1)
    (hrWeight : 2 ^ (m - 12364) ∣ r + 1) : False := by
  have hX : 0 < (1 + 11 ^ (2 * t) : ℕ) := by
    rw [Nat.add_comm]
    exact Nat.succ_pos _
  obtain ⟨δ, hδ, hδHi, hDiv⟩ :=
    eleven_direct_supplier_correction_lt_14156 hm hX hCut hy hrLe hrDvd hrWeight
  exact hδHi.not_ge ((far_three_prefix_eleven_residue_gap ht htLo htHi).trans
    (least_pos_correction_le_of_dvd_add (Nat.pow_pos Nat.zero_lt_two) hδ hDiv))

#print axioms eleven_direct_supplier_correction_lt_14156
#print axioms far_three_prefix_eleven_window_length
#print axioms far_three_prefix_eleven_residue_gap
#print axioms no_far_three_prefix_eleven_direct_supplier

end OMA.Erdos1052Z11FarThreePrefixResidue
