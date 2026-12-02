import Erdos1052Z11FarOneParentRowCheck

namespace OMA.Erdos1052Z11FarOneParentNoCoreRows

open OMA.Erdos1052Z11FarOneParentRowCheck
  (farOneParentCheckRows farOneParentMultiplierRows)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def noCoreRows (j : ℕ) : Bool :=
  farOneParentCheckRows j (farOneParentMultiplierRows 0 j)

private theorem rows_zero : noCoreRows 0 = true := by decide +kernel
private theorem rows_two : noCoreRows 2 = true := by decide +kernel
private theorem rows_four : noCoreRows 4 = true := by decide +kernel
private theorem rows_six : noCoreRows 6 = true := by decide +kernel
private theorem rows_eight : noCoreRows 8 = true := by decide +kernel
private theorem rows_ten : noCoreRows 10 = true := by decide +kernel
private theorem rows_twelve : noCoreRows 12 = true := by decide +kernel
private theorem rows_fourteen : noCoreRows 14 = true := by decide +kernel
private theorem rows_sixteen : noCoreRows 16 = true := by decide +kernel
private theorem rows_eighteen : noCoreRows 18 = true := by decide +kernel
private theorem rows_twenty : noCoreRows 20 = true := by decide +kernel
private theorem rows_twenty_two : noCoreRows 22 = true := by decide +kernel

/-- The single exterior factor gives a checked row for every permitted even exponent. -/
theorem far_one_parent_rows_no_core {j : ℕ} (hj : j ≤ 22) (hjEven : j % 2 = 0) :
    farOneParentCheckRows j (farOneParentMultiplierRows 0 j) = true := by
  change noCoreRows j = true
  have hCases : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 10 ∨ j = 12 ∨
      j = 14 ∨ j = 16 ∨ j = 18 ∨ j = 20 ∨ j = 22 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows_zero
  · exact rows_two
  · exact rows_four
  · exact rows_six
  · exact rows_eight
  · exact rows_ten
  · exact rows_twelve
  · exact rows_fourteen
  · exact rows_sixteen
  · exact rows_eighteen
  · exact rows_twenty
  · exact rows_twenty_two

#print axioms far_one_parent_rows_no_core

end OMA.Erdos1052Z11FarOneParentNoCoreRows
