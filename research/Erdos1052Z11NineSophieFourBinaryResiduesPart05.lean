import Erdos1052Z11NineSophieFourBinaryResidueKernel

namespace OMA.Erdos1052Z11NineSophieFourBinaryResidues

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 10000

private theorem checked0 : sophieFourLowCoinWindow 32049 512 = true := by
  decide +kernel

private theorem checked1 : sophieFourLowCoinWindow 32561 512 = true := by
  decide +kernel

private theorem checked2 : sophieFourLowCoinWindow 33073 512 = true := by
  decide +kernel

private theorem checked3 : sophieFourLowCoinWindow 33585 512 = true := by
  decide +kernel

private theorem checked4 : sophieFourLowCoinWindow 34097 512 = true := by
  decide +kernel

private theorem checked5 : sophieFourLowCoinWindow 34609 512 = true := by
  decide +kernel

private theorem checked6 : sophieFourLowCoinWindow 35121 512 = true := by
  decide +kernel

private theorem checked7 : sophieFourLowCoinWindow 35633 512 = true := by
  decide +kernel

private theorem checked8 : sophieFourLowCoinWindow 36145 512 = true := by
  decide +kernel

private theorem checked9 : sophieFourLowCoinWindow 36657 512 = true := by
  decide +kernel

private theorem checked10 : sophieFourLowCoinWindow 37169 512 = true := by
  decide +kernel

private theorem checked11 : sophieFourLowCoinWindow 37681 512 = true := by
  decide +kernel

theorem sophie_four_low_coin_batch_05 : sophieFourLowCoinBatch 5 = true := by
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

#print axioms sophie_four_low_coin_batch_05

end OMA.Erdos1052Z11NineSophieFourBinaryResidues
