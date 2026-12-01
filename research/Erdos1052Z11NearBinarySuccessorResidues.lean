import Erdos1052Z11NearSophieSuccessorRows
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11FarShortElevenSlices

namespace OMA.Erdos1052Z11NearBinarySuccessorResidues

open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices near_eighteen_binary_half_index_count)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_of_slices)

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 60000

private def SuccessorResidues (s : ℕ) (sign : Bool) : Prop :=
  let C := sophieNormalizedBlock s sign
  (¬ 11 ^ 16 ∣ C + 1) ∧ (¬ 11 ^ 16 ∣ C - 1) ∧
    (C % 11 ^ 440 + 2 * 11 ^ 15 * 10 ^ 256 < 11 ^ 440) ∧ 2 ^ 2500 ≤ C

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

/-- Each normalized Sophie block in the close profiles satisfies the successor
congruences and the lower bound used in the product estimates. -/
theorem near_binary_successor_residues_of_mem {s : ℕ}
    (hs : s ∈ nearEighteenBinaryHalfIndices) (sign : Bool) :
    let C := sophieNormalizedBlock s sign
    (¬ 11 ^ 16 ∣ C + 1) ∧ (¬ 11 ^ 16 ∣ C - 1) ∧
      (C % 11 ^ 440 + 2 * 11 ^ 15 * 10 ^ 256 < 11 ^ 440) ∧ 2 ^ 2500 ≤ C := by
  have hRow := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_rows_checked s hs)
  cases sign
  · exact of_decide_eq_true hRow.1
  · exact of_decide_eq_true hRow.2

theorem near_binary_successor_large_product_bound :
    (4 : ℕ) * 11 ^ 454 * 10 ^ 256 < 2 ^ 2500 := by
  decide +kernel

theorem near_binary_successor_small_product_bound :
    (2 : ℕ) * 11 ^ 15 * 10 ^ 512 < 2 ^ 2500 := by
  decide +kernel

#print axioms near_binary_successor_residues_of_mem
#print axioms near_binary_successor_large_product_bound
#print axioms near_binary_successor_small_product_bound

end OMA.Erdos1052Z11NearBinarySuccessorResidues
