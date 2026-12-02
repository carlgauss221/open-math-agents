import Erdos1052Z11NineSophieFourBinaryResidueKernel

namespace OMA.Erdos1052Z11NineSophieFourBinaryResidues

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 10000

private theorem checked0 : sophieFourLowCoinWindow 25905 512 = true := by
  decide +kernel

private theorem checked1 : sophieFourLowCoinWindow 26417 512 = true := by
  decide +kernel

private theorem checked2 : sophieFourLowCoinWindow 26929 512 = true := by
  decide +kernel

private theorem checked3 : sophieFourLowCoinWindow 27441 512 = true := by
  decide +kernel

private theorem checked4 : sophieFourLowCoinWindow 27953 512 = true := by
  decide +kernel

private theorem checked5 : sophieFourLowCoinWindow 28465 512 = true := by
  decide +kernel

private theorem checked6 : sophieFourLowCoinWindow 28977 512 = true := by
  decide +kernel

private theorem checked7 : sophieFourLowCoinWindow 29489 512 = true := by
  decide +kernel

private theorem checked8 : sophieFourLowCoinWindow 30001 512 = true := by
  decide +kernel

private theorem checked9 : sophieFourLowCoinWindow 30513 512 = true := by
  decide +kernel

private theorem checked10 : sophieFourLowCoinWindow 31025 512 = true := by
  decide +kernel

private theorem checked11 : sophieFourLowCoinWindow 31537 512 = true := by
  decide +kernel

theorem sophie_four_low_coin_batch_04 : sophieFourLowCoinBatch 4 = true := by
  unfold sophieFourLowCoinBatch
  apply List.all_eq_true.mpr
  intro i hi
  have hBound : i < 12 := List.mem_range.mp hi
  have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11

#print axioms sophie_four_low_coin_batch_04

end OMA.Erdos1052Z11NineSophieFourBinaryResidues
