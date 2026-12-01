import Erdos1052Z11FarJointHalfIndexData
import Erdos1052Z11FarTightElevenDirectResidue

namespace OMA.Erdos1052Z11FarJointElevenResidues

open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369 (elevenHalfPrimesBelow15369)
open OMA.Erdos1052Z11FarJointHalfIndexCatalog
  (FarJointHalfIndexRow farJointHalfIndexRows far_joint_eleven_rows_cover
    farJointRowBlock00 farJointRowBlock08 farJointRowBlock16 farJointRowBlock24
    farJointRowBlock32 farJointRowBlock40 farJointRowBlock48 farJointRowBlock56 farJointRowBlock64)
open OMA.Erdos1052Z11FarTightElevenDirectResidue (residue_exponent_le_of_upper_power)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 25000

private def rowResidueCheck (row : FarJointHalfIndexRow) : Bool :=
  let X : ℕ := 1 + 11 ^ (2 * row.elevenIndex)
  let M : ℕ := 2 ^ (row.logFloor + 1 - 665)
  decide ((2 : ℕ) ^ row.logFloor ≤ X ∧ (2 : ℕ) ^ 667 ≤ M - X % M)

private theorem row_block_00_checked : farJointRowBlock00.all rowResidueCheck = true := by
  decide +kernel

private theorem row_block_08_checked : farJointRowBlock08.all rowResidueCheck = true := by
  decide +kernel

private theorem row_block_16_checked : farJointRowBlock16.all rowResidueCheck = true := by
  decide +kernel

private theorem row_block_24_checked : farJointRowBlock24.all rowResidueCheck = true := by
  decide +kernel

private theorem row_block_32_checked : farJointRowBlock32.all rowResidueCheck = true := by
  decide +kernel

private theorem row_block_40_checked : farJointRowBlock40.all rowResidueCheck = true := by
  decide +kernel

private theorem row_block_48_checked : farJointRowBlock48.all rowResidueCheck = true := by
  decide +kernel

private theorem row_block_56_checked : farJointRowBlock56.all rowResidueCheck = true := by
  decide +kernel

private theorem row_block_64_checked : farJointRowBlock64.all rowResidueCheck = true := by
  decide +kernel

private theorem residue_rows_checked : farJointHalfIndexRows.all rowResidueCheck = true := by
  simp only [farJointHalfIndexRows, List.all_append, row_block_00_checked, row_block_08_checked,
    row_block_16_checked, row_block_24_checked, row_block_32_checked, row_block_40_checked,
    row_block_48_checked, row_block_56_checked, row_block_64_checked, Bool.and_self]

/-- One modulus per eleven index gives a residue gap for every binary
index in the strict upper window. -/
theorem far_joint_eleven_residue_obstruction {t s : ℕ}
    (ht : t ∈ elevenHalfPrimesBelow15369) (htLo : 1861 ≤ t) (htHi : t ≤ 3401)
    (hCut : 1 + 11 ^ (2 * t) < (2 : ℕ) ^ (s - 655)) :
    ∃ k : ℕ, k ≤ s - 1320 ∧ (2 : ℕ) ^ 667 ≤ 2 ^ k - (1 + 11 ^ (2 * t)) % 2 ^ k := by
  have htWindow : t ∈ elevenHalfPrimesBelow15369.filter
      (fun u => decide (1861 ≤ u ∧ u ≤ 3401)) :=
    List.mem_filter.mpr ⟨ht, decide_eq_true ⟨htLo, htHi⟩⟩
  rw [← far_joint_eleven_rows_cover] at htWindow
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp htWindow
  have hData : (2 : ℕ) ^ row.logFloor ≤ 1 + 11 ^ (2 * row.elevenIndex) ∧
      (2 : ℕ) ^ 667 ≤ 2 ^ (row.logFloor + 1 - 665) -
        (1 + 11 ^ (2 * row.elevenIndex)) % 2 ^ (row.logFloor + 1 - 665) :=
    of_decide_eq_true (List.all_eq_true.mp residue_rows_checked row hRow)
  exact ⟨row.logFloor + 1 - 665, residue_exponent_le_of_upper_power hData.1 hCut, hData.2⟩

#print axioms far_joint_eleven_residue_obstruction

end OMA.Erdos1052Z11FarJointElevenResidues
