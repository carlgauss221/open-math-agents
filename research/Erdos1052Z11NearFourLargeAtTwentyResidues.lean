import Erdos1052Z11NearSophieSuccessorRows
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11FarShortElevenSlices

namespace OMA.Erdos1052Z11NearFourLargeAtTwentyResidues

open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices near_eighteen_binary_half_index_count)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_of_slices)

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 60000

private def SuccessorResidues (s : ℕ) (sign : Bool) : Prop :=
  let C := sophieNormalizedBlock s sign
  (C % 11 ^ 395 + 10 ^ 400 < 11 ^ 395) ∧
    (C % 11 ^ 405 + 10 ^ 410 < 11 ^ 405) ∧
    (s = 2657 ∨ s = 2659 ∨ 2 ^ 2893 ≤ C)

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

/-- Both corrections fit their moduli. Outside the two earliest half-indices
the normalized Sophie blocks also satisfy the larger size bound. -/
theorem near_four_large_at_twenty_residues_of_mem {s : ℕ}
    (hs : s ∈ nearEighteenBinaryHalfIndices) (sign : Bool) :
    let C := sophieNormalizedBlock s sign
    (C % 11 ^ 395 + 10 ^ 400 < 11 ^ 395) ∧
      (C % 11 ^ 405 + 10 ^ 410 < 11 ^ 405) ∧
      (s = 2657 ∨ s = 2659 ∨ 2 ^ 2893 ≤ C) := by
  change SuccessorResidues s sign
  have hRow := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_rows_checked s hs)
  cases sign
  · exact (of_decide_eq_true hRow.1 : SuccessorResidues s false)
  · exact (of_decide_eq_true hRow.2 : SuccessorResidues s true)

theorem near_four_large_at_twenty_400_product_bound :
    (2 : ℕ) * 11 ^ 394 * 10 ^ 400 < 2 ^ 2893 := by
  decide +kernel

theorem near_four_large_at_twenty_410_product_bound :
    (2 : ℕ) * 11 ^ 404 * 10 ^ 410 < 2 ^ 2893 := by
  decide +kernel

/-- Each block at the two earliest half-indices has a modulus for the
smaller cofactor bound. -/
theorem near_four_large_at_twenty_early_check {s : ℕ} (hs : s = 2657 ∨ s = 2659)
    (sign : Bool) :
    let C := sophieNormalizedBlock s sign
    ∃ k : ℕ, 0 < k ∧ (C % 11 ^ k + 3 * 10 ^ 399 < 11 ^ k) ∧
      2 * 11 ^ (k - 1) * (3 * 10 ^ 399) < C := by
  rcases hs with rfl | rfl <;> cases sign
  · exact ⟨385, by decide +kernel⟩
  · exact ⟨384, by decide +kernel⟩
  · exact ⟨385, by decide +kernel⟩
  · exact ⟨385, by decide +kernel⟩

/-- The plus block at half-index 2659 allows the larger power-of-ten cap
after choosing a smaller modulus. -/
theorem near_four_large_at_twenty_2659_plus_check :
    let C := sophieNormalizedBlock 2659 true
    (C % 11 ^ 385 + 10 ^ 400 < 11 ^ 385) ∧ 2 * 11 ^ 384 * 10 ^ 400 < C := by
  decide +kernel

#print axioms near_four_large_at_twenty_residues_of_mem
#print axioms near_four_large_at_twenty_400_product_bound
#print axioms near_four_large_at_twenty_410_product_bound
#print axioms near_four_large_at_twenty_early_check
#print axioms near_four_large_at_twenty_2659_plus_check

end OMA.Erdos1052Z11NearFourLargeAtTwentyResidues
