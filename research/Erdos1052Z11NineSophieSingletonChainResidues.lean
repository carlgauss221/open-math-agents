import Erdos1052Z11NineSophieCompanionResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieSingletonChainResidues

open private residueRow residueWindow row_of_window bounds_of_row
  from Erdos1052Z11NineSophieCompanionResidues

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 110000

private abbrev chainModulus : ℕ := 11 ^ 1500
private abbrev chainMargin : ℕ := 10 ^ 1547

private abbrev chainResidueWindow (start length : ℕ) : Bool :=
  residueWindow chainModulus 0 (chainModulus - chainMargin) start length

private def chainResidueBatch (batch : ℕ) : Bool :=
  (List.range (min 12 (94 - 12 * batch))).all fun i =>
    chainResidueWindow (5139 + 512 * (12 * batch + i)) 512

private theorem batch00 : chainResidueBatch 0 = true := by decide +kernel
private theorem batch01 : chainResidueBatch 1 = true := by decide +kernel
private theorem batch02 : chainResidueBatch 2 = true := by decide +kernel
private theorem batch03 : chainResidueBatch 3 = true := by decide +kernel
private theorem batch04 : chainResidueBatch 4 = true := by decide +kernel
private theorem batch05 : chainResidueBatch 5 = true := by decide +kernel
private theorem batch06 : chainResidueBatch 6 = true := by decide +kernel
private theorem batch07 : chainResidueBatch 7 = true := by decide +kernel
private theorem prefix_checked : chainResidueWindow 4911 228 = true := by decide +kernel
private theorem tail_checked : chainResidueWindow 53267 151 = true := by decide +kernel

private theorem batch_checked {batch : ℕ} (hb : batch < 8) : chainResidueBatch batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 ∨
      batch = 4 ∨ batch = 5 ∨ batch = 6 ∨ batch = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact batch00
  · exact batch01
  · exact batch02
  · exact batch03
  · exact batch04
  · exact batch05
  · exact batch06
  · exact batch07

private theorem complete_window_checked {i : ℕ} (hi : i < 94) :
    chainResidueWindow (5139 + 512 * i) 512 = true := by
  have hBatch := batch_checked (batch := i / 12) (by omega)
  have hOffset : i % 12 < min 12 (94 - 12 * (i / 12)) :=
    lt_min (Nat.mod_lt i (by decide)) (by omega)
  unfold chainResidueBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 12) (List.mem_range.mpr hOffset)
  rwa [Nat.div_add_mod] at hWindow

private theorem scan_checked {a : ℕ} (hLo : 5139 ≤ a) (hHi : a ≤ 53417) :
    residueRow chainModulus 0 (chainModulus - chainMargin) ((2 : ℕ) ^ (2 * a + 1) % chainModulus)
      ((2 : ℕ) ^ (a + 1) % chainModulus) = true := by
  by_cases hFull : a < 53267
  · let i := a - 5139
    have hBlock : i / 512 < 94 := by dsimp only [i]; omega
    have hEq : 5139 + 512 * (i / 512) + i % 512 = a := by
      rw [Nat.add_assoc, Nat.div_add_mod]
      exact Nat.add_sub_of_le hLo
    have hRow := row_of_window (complete_window_checked hBlock) (Nat.mod_lt i (by decide))
    rwa [hEq] at hRow
  · have hOffset : a - 53267 < 151 := by omega
    have hRow := row_of_window tail_checked hOffset
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hRow

/-- Both Sophie residues have the stated upper margin modulo `11^1500`. -/
theorem sophie_singleton_chain_residue_upper {u : ℕ} (hLo : 9823 ≤ u) (hHi : u ≤ 106835)
    (hOdd : Odd u) (sign : Bool) :
    (if sign then (2 : ℕ) ^ u + 1 + 2 ^ ((u + 1) / 2)
      else 2 ^ u + 1 - 2 ^ ((u + 1) / 2)) % (11 : ℕ) ^ 1500 + 10 ^ 1547 < 11 ^ 1500 := by
  let a := u / 2
  have hU : 2 * a + 1 = u := by
    have hParity := Nat.odd_iff.mp hOdd
    dsimp only [a]
    omega
  have hMid : a + 1 = (u + 1) / 2 := by omega
  have haLo : 4911 ≤ a := by omega
  have haHi : a ≤ 53417 := by omega
  have hRow : residueRow chainModulus 0 (chainModulus - chainMargin)
      ((2 : ℕ) ^ (2 * a + 1) % chainModulus) ((2 : ℕ) ^ (a + 1) % chainModulus) = true := by
    by_cases hPrefix : a < 5139
    · have hOffset : a - 4911 < 228 := by omega
      have hRow := row_of_window prefix_checked hOffset
      rwa [Nat.add_sub_of_le haLo] at hRow
    · exact scan_checked (Nat.le_of_not_gt hPrefix) haHi
  rw [hU, hMid] at hRow
  have hShift : (2 : ℕ) ^ ((u + 1) / 2) ≤ 2 ^ u + 1 :=
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans (Nat.le_add_right _ _)
  have hModulus : 0 < chainModulus := Nat.pow_pos (by decide : 0 < (11 : ℕ))
  exact Nat.add_lt_of_lt_sub (bounds_of_row hModulus hShift hRow sign).2

#print axioms sophie_singleton_chain_residue_upper

end OMA.Erdos1052Z11NineSophieSingletonChainResidues
