import Erdos1052Z11NineSophieExtendedResiduesForThree
import Erdos1052Z11NineSophieFourBinarySmallCheck
import Erdos1052Z11NineSophieFourBinaryResiduesPart00
import Erdos1052Z11NineSophieFourBinaryResiduesPart01
import Erdos1052Z11NineSophieFourBinaryResiduesPart02
import Erdos1052Z11NineSophieFourBinaryResiduesPart03
import Erdos1052Z11NineSophieFourBinaryResiduesPart04
import Erdos1052Z11NineSophieFourBinaryResiduesPart05
import Erdos1052Z11NineSophieFourBinaryResiduesPart06
import Erdos1052Z11NineSophieFourBinaryResiduesPart07
import Erdos1052Z11NineSophieFourBinaryResiduesPart08

namespace OMA.Erdos1052Z11NineSophieFourBinaryResidues

open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (extendedBinaryCandidates)
open OMA.Erdos1052Z11NineSophieExtendedResiduesForThree (sophie_three_half_index_avoids_raw_residue)

set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

private theorem batch_checked {i : ℕ} (hi : i < 9) : sophieFourLowCoinBatch i = true := by
  have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sophie_four_low_coin_batch_00
  · exact sophie_four_low_coin_batch_01
  · exact sophie_four_low_coin_batch_02
  · exact sophie_four_low_coin_batch_03
  · exact sophie_four_low_coin_batch_04
  · exact sophie_four_low_coin_batch_05
  · exact sophie_four_low_coin_batch_06
  · exact sophie_four_low_coin_batch_07
  · exact sophie_four_low_coin_batch_08

private theorem full_window_checked {i : ℕ} (hi : i < 101) :
    sophieFourLowCoinWindow (1329 + 512 * i) 512 = true := by
  have hBatch := batch_checked (i := i / 12) (by omega)
  have hOffset : i % 12 < min 12 (101 - 12 * (i / 12)) :=
    lt_min (Nat.mod_lt _ (by decide)) (by omega)
  unfold sophieFourLowCoinBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 12) (List.mem_range.mpr hOffset)
  rwa [Nat.div_add_mod i 12] at hWindow

/-- The extended binary half-index range avoids the four small Sophie residues. -/
theorem sophie_four_half_index_avoids_raw_residue {u : ℕ} (hIndex : u ∈ extendedBinaryCandidates)
    (hLo : 2657 ≤ u) (hHi : u ≤ 106835) (hOdd : Odd u) (sign : Bool) :
    (((2 : ℕ) ^ ((u + 1) / 2) % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641 ∉
      ([2, 10, 14639, 14631] : List ℕ) := by
  by_cases hOld : 4157 ≤ u
  · exact sophie_three_half_index_avoids_raw_residue hIndex hOld hHi hOdd sign
  · exact sophie_four_lower_avoids_raw_residue (a := (u + 1) / 2) (by omega) (by omega) sign

/-- Neither sign approaches the ends of the interval modulo the lower eleven power. -/
theorem sophie_four_raw_low_coin_gap {u : ℕ} (hLo : 2657 ≤ u) (hHi : u ≤ 106835)
    (hOdd : Odd u) (sign : Bool) :
    let M : ℕ := 11 ^ 260
    let r := (((2 : ℕ) ^ ((u + 1) / 2) % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
    10 ^ 259 < r ∧ r + 10 ^ 259 < M := by
  let a := (u + 1) / 2
  have hDouble : 2 * a = u + 1 := by
    have hParity := Nat.odd_iff.mp hOdd
    dsimp only [a]
    omega
  have haLo : 1329 ≤ a := by
    have hLower : 2658 ≤ 2 * a := by rw [hDouble]; omega
    omega
  have haHi : a ≤ 53418 := by
    have hUpper : 2 * a ≤ 106836 := by rw [hDouble]; omega
    omega
  by_cases hFull : a < 53041
  · let d := a - 1329
    have hBlock : d / 512 < 101 := by dsimp only [d]; omega
    have hGap := sophie_four_low_coin_gap_of_window (full_window_checked hBlock)
      (Nat.mod_lt d (by decide : 0 < 512)) sign
    have hEq : 1329 + 512 * (d / 512) + d % 512 = a := by
      rw [Nat.add_assoc, Nat.div_add_mod]
      exact Nat.add_sub_of_le haLo
    rwa [hEq] at hGap
  · have hOffset : a - 53041 < 378 := by omega
    have hGap := sophie_four_low_coin_gap_of_window sophie_four_low_coin_tail hOffset sign
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hGap

#print axioms sophie_four_half_index_avoids_raw_residue
#print axioms sophie_four_raw_low_coin_gap

end OMA.Erdos1052Z11NineSophieFourBinaryResidues
