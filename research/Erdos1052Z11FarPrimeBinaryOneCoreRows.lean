import Erdos1052Z11FarPrimeBinaryOneCoreRowsZeroHead
import Erdos1052Z11FarPrimeBinaryOneCoreRowsZeroTail
import Erdos1052Z11FarPrimeBinaryOneCoreRowsTwo
import Erdos1052Z11FarPrimeBinaryOneCoreRowsFour
import Erdos1052Z11FarPrimeBinaryOneCoreRowsSix
import Erdos1052Z11FarPrimeBinaryOneCoreRowsHigh

namespace OMA.Erdos1052Z11FarPrimeBinaryOneCoreRows

open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck (all_rows_of_take_drop)
open OMA.Erdos1052Z11FarPrimeBinarySuccessorCheck (farPrimeBinaryOneParentRow)

set_option Elab.async false

private theorem row_zero :
    (farOneParentMultiplierRows 1 0).all (farPrimeBinaryOneParentRow 0) = true :=
  all_rows_of_take_drop (k := 9) (rows := farOneParentMultiplierRows 1 0)
    Erdos1052Z11FarPrimeBinaryOneCoreRowsZeroHead.row_zero_head Erdos1052Z11FarPrimeBinaryOneCoreRowsZeroTail.row_zero_tail

/-- The one-parent successor checks pass for one core factor and every admissible exponent. -/
theorem far_prime_binary_rows_one_core {j : ℕ} (hj : j ≤ 14) (hjEven : j % 2 = 0) :
    (farOneParentMultiplierRows 1 j).all (farPrimeBinaryOneParentRow j) = true := by
  have hCases : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 10 ∨ j = 12 ∨ j = 14 := by
    omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_zero
  · exact Erdos1052Z11FarPrimeBinaryOneCoreRowsTwo.row_two
  · exact Erdos1052Z11FarPrimeBinaryOneCoreRowsFour.row_four
  · exact Erdos1052Z11FarPrimeBinaryOneCoreRowsSix.row_six
  · exact Erdos1052Z11FarPrimeBinaryOneCoreRowsHigh.row_at_08
  · exact Erdos1052Z11FarPrimeBinaryOneCoreRowsHigh.row_at_10
  · exact Erdos1052Z11FarPrimeBinaryOneCoreRowsHigh.row_at_12
  · exact Erdos1052Z11FarPrimeBinaryOneCoreRowsHigh.row_at_14

#print axioms far_prime_binary_rows_one_core

end OMA.Erdos1052Z11FarPrimeBinaryOneCoreRows
