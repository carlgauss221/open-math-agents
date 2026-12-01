import Erdos1052Z11NearSophieSuccessorRows
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11FarShortElevenSlices

namespace OMA.Erdos1052Z11FarFourLargeAtTwentyResidues

open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices near_eighteen_binary_half_index_count)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_of_slices)

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 60000

private def SuccessorResidues (s : ℕ) (sign : Bool) : Prop :=
  let C := sophieNormalizedBlock s sign
  (C % 11 ^ 360 + 10 ^ 365 < 11 ^ 360) ∧ 2 ^ 2653 ≤ C

private instance (s : ℕ) (sign : Bool) : Decidable (SuccessorResidues s sign) := by
  unfold SuccessorResidues
  infer_instance

private def rowCheck (s : ℕ) : Bool :=
  decide (SuccessorResidues s false) && decide (SuccessorResidues s true)

private theorem first_slice_checked :
    ((nearEighteenBinaryHalfIndices.drop 0).take 226).all rowCheck = true := by
  decide +kernel

private theorem second_slice_checked :
    ((nearEighteenBinaryHalfIndices.drop 226).take 226).all rowCheck = true := by
  decide +kernel

private theorem third_slice_checked :
    ((nearEighteenBinaryHalfIndices.drop 452).take 226).all rowCheck = true := by
  decide +kernel

private theorem fourth_slice_checked :
    ((nearEighteenBinaryHalfIndices.drop 678).take 226).all rowCheck = true := by
  decide +kernel

private theorem all_rows_checked : nearEighteenBinaryHalfIndices.all rowCheck = true := by
  apply all_of_slices (size := 226) (parts := 4)
  · decide
  · exact near_eighteen_binary_half_index_count.le
  · intro i hi
    interval_cases i
    · exact first_slice_checked
    · exact second_slice_checked
    · exact third_slice_checked
    · exact fourth_slice_checked

/-- The normalized Sophie blocks leave room for the additive correction
modulo (11^{360}) and satisfy the common lower bound. -/
theorem far_four_large_at_twenty_residues_of_mem {s : ℕ}
    (hs : s ∈ nearEighteenBinaryHalfIndices) (sign : Bool) :
    let C := sophieNormalizedBlock s sign
    (C % 11 ^ 360 + 10 ^ 365 < 11 ^ 360) ∧ 2 ^ 2653 ≤ C := by
  change SuccessorResidues s sign
  have hRow := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_rows_checked s hs)
  cases sign
  · exact (of_decide_eq_true hRow.1 : SuccessorResidues s false)
  · exact (of_decide_eq_true hRow.2 : SuccessorResidues s true)

theorem far_four_large_at_twenty_product_bound :
    (2 : ℕ) * 11 ^ 359 * 10 ^ 365 < 2 ^ 2653 := by
  decide +kernel

#print axioms far_four_large_at_twenty_residues_of_mem
#print axioms far_four_large_at_twenty_product_bound

end OMA.Erdos1052Z11FarFourLargeAtTwentyResidues
