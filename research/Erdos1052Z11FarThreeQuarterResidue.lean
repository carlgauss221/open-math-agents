import Erdos1052Z11ElevenHalfPrimesBelow15369
import Erdos1052Z11FarTightElevenDirectResidue

namespace OMA.Erdos1052Z11FarThreeQuarterResidue

open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369 (elevenHalfPrimesBelow15369)
open OMA.Erdos1052Z11FarTightElevenDirectResidue (least_pos_correction_le_of_dvd_add)

/-- A direct supplier bounds the correction to a multiple of the terminal weight. -/
theorem direct_supplier_correction_with_product_bound {X y r M : ℕ}
    (hX : 0 < X) (hy : y ∣ X) (hrLe : r + 1 ≤ y) (hrDvd : r ∣ y + 1)
    (hrWeight : M ∣ r + 1) :
    ∃ δ : ℕ, 0 < δ ∧ δ * r ≤ 2 * X ∧ M ∣ X + δ := by
  obtain ⟨a, ha⟩ := hy
  obtain ⟨c, hc⟩ := hrDvd
  have haPos : 0 < a := by
    by_contra! hZero
    rw [show a = 0 by omega, Nat.mul_zero] at ha
    omega
  have hAcr : a * c * r = X + a := calc
    _ = a * (r * c) := by ac_rfl
    _ = a * (y + 1) := by rw [← hc]
    _ = X + a := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm a y, ← ha]
  refine ⟨a + a * c, by omega, ?_, ?_⟩
  · calc
      (a + a * c) * r = X + a * (r + 1) := by
        rw [Nat.add_mul, hAcr, Nat.mul_add, Nat.mul_one]
        ac_rfl
      _ ≤ X + a * y := Nat.add_le_add_left (Nat.mul_le_mul_left _ hrLe) _
      _ = 2 * X := by rw [Nat.mul_comm a y, ← ha]; omega
  · have hDivEq : X + (a + a * c) = (a * c) * (r + 1) := by
      rw [Nat.mul_add, Nat.mul_one, hAcr, Nat.add_assoc]
    rw [hDivEq]
    exact Nat.dvd_mul_left_of_dvd hrWeight _

/-- A residue gap larger than the correction budget excludes a direct supplier. -/
theorem no_direct_supplier_of_residue_gap {X y r k logFloor : ℕ}
    (hk : 0 < k) (hX : 0 < X) (hXHi : X < 2 ^ (logFloor + 1))
    (hy : y ∣ X) (hrLe : r + 1 ≤ y) (hrDvd : r ∣ y + 1)
    (hrWeight : 2 ^ k ∣ r + 1)
    (hGap : 2 ^ (logFloor + 3 - k) ≤ 2 ^ k - X % 2 ^ k) : False := by
  obtain ⟨δ, hδ, hδr, hDiv⟩ := direct_supplier_correction_with_product_bound hX hy hrLe hrDvd hrWeight
  have hrSize : (2 : ℕ) ^ (k - 1) * 2 ≤ r + 1 := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
    exact Nat.le_of_dvd (Nat.succ_pos r) hrWeight
  have hrHalf : (2 : ℕ) ^ (k - 1) ≤ r := by
    have hPos : 0 < (2 : ℕ) ^ (k - 1) := Nat.pow_pos Nat.zero_lt_two
    omega
  have hδBound : (2 : ℕ) ^ (k - 1) * δ < 2 ^ (k - 1) * 2 ^ (logFloor + 3 - k) := calc
    _ = δ * 2 ^ (k - 1) := Nat.mul_comm _ _
    _ ≤ δ * r := Nat.mul_le_mul_left _ hrHalf
    _ ≤ 2 * X := hδr
    _ < 2 * 2 ^ (logFloor + 1) := Nat.mul_lt_mul_of_pos_left hXHi Nat.zero_lt_two
    _ = 2 ^ (logFloor + 2) := (pow_succ' (2 : ℕ) (logFloor + 1)).symm
    _ ≤ 2 ^ (k - 1) * 2 ^ (logFloor + 3 - k) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact (Nat.lt_of_mul_lt_mul_left hδBound).not_ge
    (hGap.trans (least_pos_correction_le_of_dvd_add (Nat.pow_pos Nat.zero_lt_two) hδ hDiv))

/-- The smallest relevant quarter-index gives the common residue modulus. -/
def farThreeQuarterResidueExponent (logFloor : ℕ) : ℕ :=
  2 * max 6632 ((logFloor + 1323) / 3) - 1319

theorem far_three_quarter_residue_exp_bounds {m X logFloor : ℕ}
    (hm : 26530 ≤ m) (hm4 : m % 4 = 2) (hFloor : 2 ^ logFloor ≤ X)
    (hCut : X < 2 ^ (3 * (m / 4) - 1320)) :
    0 < farThreeQuarterResidueExponent logFloor ∧ farThreeQuarterResidueExponent logFloor ≤ m / 2 - 1320 := by
  have hExp : logFloor < 3 * (m / 4) - 1320 := by
    by_contra! hGe
    exact hCut.not_ge ((Nat.pow_le_pow_right Nat.zero_lt_two hGe).trans hFloor)
  have hU0 : 6632 ≤ max 6632 ((logFloor + 1323) / 3) := le_max_left _ _
  have hUM : max 6632 ((logFloor + 1323) / 3) ≤ m / 4 := max_le (by omega) (by omega)
  unfold farThreeQuarterResidueExponent
  constructor <;> omega

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 40000

private def elevenResidueWindow : List ℕ :=
  elevenHalfPrimesBelow15369.filter (fun t => decide (1861 ≤ t ∧ t ≤ 5051))

/-- The candidate floor is checked by both exact power comparisons. -/
private def candidateFloor (t : ℕ) : ℕ := 34594316 * (2 * t) / 10000000

private def elevenResidueCheck (t : ℕ) : Bool :=
  let X : ℕ := 1 + 11 ^ (2 * t)
  let logFloor := candidateFloor t
  let k := farThreeQuarterResidueExponent logFloor
  let M : ℕ := 2 ^ k
  decide ((2 : ℕ) ^ logFloor ≤ X ∧ X < 2 ^ (logFloor + 1) ∧ (2 : ℕ) ^ (logFloor + 3 - k) ≤ M - X % M)

private def residueBlocks : List (List ℕ) :=
  ([0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128] : List ℕ).map
    (fun i => (elevenResidueWindow.drop i).take 8)

private theorem residue_blocks_complete : residueBlocks.flatten = elevenResidueWindow := by
  decide +kernel

private theorem residue_blocks_checked : residueBlocks.all (fun ts => ts.all elevenResidueCheck) = true := by
  simp only [residueBlocks, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  repeat' apply And.intro
  all_goals decide +kernel

theorem far_three_quarter_eleven_window_length :
    (elevenHalfPrimesBelow15369.filter (fun t => decide (1861 ≤ t ∧ t ≤ 5051))).length = 131 := by
  decide +kernel

/-- Each certified residual gap applies to every binary exponent in the strict window. -/
theorem far_three_quarter_eleven_residue_obstruction {t m : ℕ}
    (ht : t ∈ elevenHalfPrimesBelow15369) (htLo : 1861 ≤ t) (htHi : t ≤ 5051)
    (hm : 26530 ≤ m) (hm4 : m % 4 = 2)
    (hCut : 1 + 11 ^ (2 * t) < (2 : ℕ) ^ (3 * (m / 4) - 1320)) :
    ∃ k logFloor : ℕ, 0 < k ∧ k ≤ m / 2 - 1320 ∧
      1 + 11 ^ (2 * t) < (2 : ℕ) ^ (logFloor + 1) ∧
      (2 : ℕ) ^ (logFloor + 3 - k) ≤ 2 ^ k - (1 + 11 ^ (2 * t)) % 2 ^ k := by
  have hWindow : t ∈ elevenResidueWindow := List.mem_filter.mpr ⟨ht, decide_eq_true ⟨htLo, htHi⟩⟩
  have hAll : elevenResidueWindow.all elevenResidueCheck = true := by
    rw [← residue_blocks_complete, List.all_flatten]
    exact residue_blocks_checked
  let logFloor := candidateFloor t
  let k := farThreeQuarterResidueExponent logFloor
  have hData : (2 : ℕ) ^ logFloor ≤ 1 + 11 ^ (2 * t) ∧
      1 + 11 ^ (2 * t) < (2 : ℕ) ^ (logFloor + 1) ∧
      (2 : ℕ) ^ (logFloor + 3 - k) ≤ 2 ^ k - (1 + 11 ^ (2 * t)) % 2 ^ k :=
    of_decide_eq_true (List.all_eq_true.mp hAll t hWindow)
  obtain ⟨hLower, hUpper, hGap⟩ := hData
  obtain ⟨hkPos, hkHi⟩ := far_three_quarter_residue_exp_bounds hm hm4 hLower hCut
  exact ⟨_, _, hkPos, hkHi, hUpper, hGap⟩

theorem no_far_three_quarter_eleven_direct_supplier {t m y r : ℕ}
    (ht : t ∈ elevenHalfPrimesBelow15369) (htLo : 1861 ≤ t) (htHi : t ≤ 5051)
    (hm : 26530 ≤ m) (hm4 : m % 4 = 2)
    (hCut : 1 + 11 ^ (2 * t) < (2 : ℕ) ^ (3 * (m / 4) - 1320))
    (hy : y ∣ 1 + 11 ^ (2 * t)) (hrLe : r + 1 ≤ y) (hrDvd : r ∣ y + 1)
    (hrWeight : 2 ^ (m / 2 - 1320) ∣ r + 1) : False := by
  obtain ⟨k, logFloor, hk, hkHi, hUpper, hGap⟩ :=
    far_three_quarter_eleven_residue_obstruction ht htLo htHi hm hm4 hCut
  have hPos : 0 < (1 + 11 ^ (2 * t) : ℕ) := by
    rw [Nat.add_comm]
    exact Nat.succ_pos _
  exact no_direct_supplier_of_residue_gap hk hPos hUpper hy hrLe hrDvd
    ((pow_dvd_pow (2 : ℕ) hkHi).trans hrWeight) hGap

#print axioms direct_supplier_correction_with_product_bound
#print axioms no_direct_supplier_of_residue_gap
#print axioms far_three_quarter_residue_exp_bounds
#print axioms far_three_quarter_eleven_window_length
#print axioms far_three_quarter_eleven_residue_obstruction
#print axioms no_far_three_quarter_eleven_direct_supplier

end OMA.Erdos1052Z11FarThreeQuarterResidue
