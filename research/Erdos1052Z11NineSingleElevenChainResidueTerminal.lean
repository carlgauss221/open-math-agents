import Erdos1052Z11NineSingleElevenChainResidueSupport

namespace OMA.Erdos1052Z11NineSingleElevenChainResidues

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 250000

private theorem batch00_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 0 = true := by
  decide +kernel

private theorem batch01_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 1 = true := by
  decide +kernel

private theorem batch02_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 2 = true := by
  decide +kernel

private theorem batch03_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 3 = true := by
  decide +kernel

private theorem batch04_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 4 = true := by
  decide +kernel

private theorem batch05_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 5 = true := by
  decide +kernel

private theorem batch06_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 6 = true := by
  decide +kernel

private theorem batch07_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 7 = true := by
  decide +kernel

private theorem batch08_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 8 = true := by
  decide +kernel

private theorem batch09_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 9 = true := by
  decide +kernel

private theorem batch10_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 10 = true := by
  decide +kernel

private theorem batch11_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 11 = true := by
  decide +kernel

private theorem batch12_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 12 = true := by
  decide +kernel

private theorem batch13_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 13 = true := by
  decide +kernel

private theorem batch14_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 14 = true := by
  decide +kernel

private theorem batch15_checked :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) 15 = true := by
  decide +kernel

private theorem batches_checked (batch : ℕ) (hBatch : batch < 16) :
    chainResidueBatchCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 ∨
      batch = 4 ∨ batch = 5 ∨ batch = 6 ∨ batch = 7 ∨
      batch = 8 ∨ batch = 9 ∨ batch = 10 ∨ batch = 11 ∨
      batch = 12 ∨ batch = 13 ∨ batch = 14 ∨ batch = 15 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact batch00_checked
  · exact batch01_checked
  · exact batch02_checked
  · exact batch03_checked
  · exact batch04_checked
  · exact batch05_checked
  · exact batch06_checked
  · exact batch07_checked
  · exact batch08_checked
  · exact batch09_checked
  · exact batch10_checked
  · exact batch11_checked
  · exact batch12_checked
  · exact batch13_checked
  · exact batch14_checked
  · exact batch15_checked

private theorem tail_checked :
    chainResidueTailCheck (2 ^ 3715) (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) = true := by
  decide +kernel

theorem nine_single_eleven_chain_terminal_residue {t : ℕ} (ht : t ≤ 124933) :
    (11 : ℕ) ^ (2 * t) % 2 ^ 3715 + (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) < 2 ^ 3715 :=
  chain_residue_of_checked_batches batches_checked tail_checked ht

#print axioms nine_single_eleven_chain_terminal_residue

end OMA.Erdos1052Z11NineSingleElevenChainResidues
