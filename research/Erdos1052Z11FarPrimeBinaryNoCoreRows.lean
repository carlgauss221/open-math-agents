import Erdos1052Z11FarPrimeBinarySuccessorCheck

namespace OMA.Erdos1052Z11FarPrimeBinaryNoCoreRows

open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarPrimeBinarySuccessorCheck (farPrimeBinaryOneParentRow)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def check (k : ℕ) : Bool :=
  (farOneParentMultiplierRows 0 (2 * k)).all (farPrimeBinaryOneParentRow (2 * k))

private theorem check_start_zero : (List.range' 0 2).all check = true := by decide +kernel
private theorem check_start_two : (List.range' 2 2).all check = true := by decide +kernel
private theorem check_start_four : (List.range' 4 2).all check = true := by decide +kernel
private theorem check_start_six : (List.range' 6 2).all check = true := by decide +kernel
private theorem check_start_eight : (List.range' 8 4).all check = true := by decide +kernel

/-- The successors with one exterior factor and no core factor pass the prime binary window check. -/
theorem far_prime_binary_rows_no_core {j : ℕ} (hj : j ≤ 22) (hjEven : j % 2 = 0) :
    (farOneParentMultiplierRows 0 j).all (farPrimeBinaryOneParentRow j) = true := by
  have hSplit : List.range 12 =
      List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 ++
        List.range' 8 4 := by decide
  have hAll : (List.range 12).all check = true := by
    rw [hSplit]
    simp only [List.all_append, check_start_zero, check_start_two, check_start_four,
      check_start_six, check_start_eight, Bool.true_and]
  have hHalf : j / 2 ∈ List.range 12 := List.mem_range.mpr (by omega)
  have hEven : 2 * (j / 2) = j := by omega
  simpa only [check, hEven] using List.all_eq_true.mp hAll _ hHalf

#print axioms far_prime_binary_rows_no_core

end OMA.Erdos1052Z11FarPrimeBinaryNoCoreRows
