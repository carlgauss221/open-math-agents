import Erdos1052Z11NineSophieSingletonResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieEarlySingletonResidues

open OMA.Erdos1052Z11NineSophieSingletonResidues (sophie_singleton_residue_gap)
open private residueRow residueWindow row_of_window gap_of_row
  from Erdos1052Z11NineSophieSingletonResidues

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

private theorem complete_early_windows :
    (List.range 5).all (fun i => residueWindow (11 ^ 499) (10 ^ 513) (2078 + 512 * i) 512) =
      true := by
  decide +kernel

private theorem early_tail : residueWindow (11 ^ 499) (10 ^ 513) 4638 273 = true := by
  decide +kernel

private theorem early_row {a : ℕ} (hLo : 2078 ≤ a) (hHi : a < 4911) :
    residueRow (11 ^ 499) (10 ^ 513) ((2 : ℕ) ^ (2 * a + 1) % 11 ^ 499)
      ((2 : ℕ) ^ (a + 1) % 11 ^ 499) = true := by
  by_cases hFull : a < 4638
  · let i := a - 2078
    have hBlock : i / 512 < 5 := by dsimp only [i]; omega
    have hWindow := List.all_eq_true.mp complete_early_windows (i / 512) (List.mem_range.mpr hBlock)
    have hEq : 2078 + 512 * (i / 512) + i % 512 = a := by
      rw [Nat.add_assoc, Nat.div_add_mod]
      exact Nat.add_sub_of_le hLo
    have hRow := row_of_window hWindow (Nat.mod_lt i (by decide : 0 < (512 : ℕ)))
    rwa [hEq] at hRow
  · have hOffset : a - 4638 < 273 := by omega
    have hRow := row_of_window early_tail hOffset
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hRow

/-- The upper residue gap for both Sophie factors, extended down to the half-index `4157`. -/
theorem sophie_early_singleton_residue_gap {u : ℕ} (hLo : 4157 ≤ u) (hHi : u ≤ 106835)
    (hOdd : Odd u) (sign : Bool) :
    (if sign then (2 : ℕ) ^ u + 1 + 2 ^ ((u + 1) / 2)
      else 2 ^ u + 1 - 2 ^ ((u + 1) / 2)) % (11 : ℕ) ^ 499 + 10 ^ 513 < 11 ^ 499 := by
  by_cases hOld : 9823 ≤ u
  · exact sophie_singleton_residue_gap hOld hHi hOdd sign
  · let a := u / 2
    have hU : 2 * a + 1 = u := by
      have hParity := Nat.odd_iff.mp hOdd
      dsimp only [a]
      omega
    have hMid : a + 1 = (u + 1) / 2 := by omega
    have haLo : 2078 ≤ a := by omega
    have haHi : a < 4911 := by omega
    have hRow := early_row haLo haHi
    rw [hU, hMid] at hRow
    have hShift : (2 : ℕ) ^ ((u + 1) / 2) ≤ 2 ^ u + 1 :=
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans (Nat.le_add_right _ _)
    exact gap_of_row (Nat.pow_pos (by decide : 0 < (11 : ℕ))) hShift hRow sign

#print axioms sophie_early_singleton_residue_gap

end OMA.Erdos1052Z11NineSophieEarlySingletonResidues
