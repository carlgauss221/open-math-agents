import Erdos1052Z11NineSophieSecondWeightResiduesPart00
import Erdos1052Z11NineSophieSecondWeightResiduesPart01
import Erdos1052Z11NineSophieSecondWeightResiduesPart02
import Erdos1052Z11NineSophieSecondWeightResiduesPart03
import Erdos1052Z11NineSophieSecondWeightResiduesPart04
import Erdos1052Z11NineSophieSecondWeightResiduesPart05
import Erdos1052Z11NineSophieSecondWeightResiduesPart06
import Erdos1052Z11NineSophieSecondWeightResiduesPart07

namespace OMA.Erdos1052Z11NineSophieSecondWeightResidues

set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

private theorem batch_checked {i : ℕ} (hi : i < 8) : sophieSecondWeightBatch i = true := by
  have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sophie_second_weight_batch_00
  · exact sophie_second_weight_batch_01
  · exact sophie_second_weight_batch_02
  · exact sophie_second_weight_batch_03
  · exact sophie_second_weight_batch_04
  · exact sophie_second_weight_batch_05
  · exact sophie_second_weight_batch_06
  · exact sophie_second_weight_batch_07

private theorem full_window_checked {i : ℕ} (hi : i < 94) :
    sophieSecondWeightWindow (4912 + 512 * i) 512 = true := by
  have hBatch := batch_checked (i := i / 12) (by omega)
  have hOffset : i % 12 < min 12 (94 - 12 * (i / 12)) :=
    lt_min (Nat.mod_lt _ (by decide)) (by omega)
  unfold sophieSecondWeightBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 12) (List.mem_range.mpr hOffset)
  rwa [Nat.div_add_mod i 12] at hWindow

/-- Both signs of the raw Sophie residue have the stated margin modulo the eleven power. -/
theorem sophie_raw_second_weight_gap {u : ℕ} (hLo : 9823 ≤ u) (hHi : u ≤ 106835)
    (hOdd : Odd u) (sign : Bool) :
    let M : ℕ := 11 ^ 499
    let r := (((2 : ℕ) ^ ((u + 1) / 2) % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
    10 ^ 513 < r ∧ r + 10 ^ 513 < M := by
  let a := (u + 1) / 2
  have hDouble : 2 * a = u + 1 := by
    have hParity := Nat.odd_iff.mp hOdd
    dsimp only [a]
    omega
  have haLo : 4912 ≤ a := by
    have hLower : 9824 ≤ 2 * a := by rw [hDouble]; omega
    omega
  have haHi : a ≤ 53418 := by
    have hUpper : 2 * a ≤ 106836 := by rw [hDouble]; omega
    omega
  by_cases hFull : a < 53040
  · let d := a - 4912
    have hBlock : d / 512 < 94 := by dsimp only [d]; omega
    have hGap := sophie_second_weight_gap_of_window (full_window_checked hBlock)
      (Nat.mod_lt d (by decide : 0 < 512)) sign
    have hEq : 4912 + 512 * (d / 512) + d % 512 = a := by
      rw [Nat.add_assoc, Nat.div_add_mod]
      exact Nat.add_sub_of_le haLo
    rwa [hEq] at hGap
  · have hOffset : a - 53040 < 379 := by omega
    have hGap := sophie_second_weight_gap_of_window sophie_second_weight_tail hOffset sign
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hGap

#print axioms sophie_raw_second_weight_gap

end OMA.Erdos1052Z11NineSophieSecondWeightResidues
