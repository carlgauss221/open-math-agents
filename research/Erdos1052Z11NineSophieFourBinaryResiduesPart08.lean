import Erdos1052Z11NineSophieFourBinaryResidueKernel

namespace OMA.Erdos1052Z11NineSophieFourBinaryResidues

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 10000

private theorem checked0 : sophieFourLowCoinWindow 50481 512 = true := by
  decide +kernel

private theorem checked1 : sophieFourLowCoinWindow 50993 512 = true := by
  decide +kernel

private theorem checked2 : sophieFourLowCoinWindow 51505 512 = true := by
  decide +kernel

private theorem checked3 : sophieFourLowCoinWindow 52017 512 = true := by
  decide +kernel

private theorem checked4 : sophieFourLowCoinWindow 52529 512 = true := by
  decide +kernel

theorem sophie_four_low_coin_tail : sophieFourLowCoinWindow 53041 378 = true := by
  decide +kernel

theorem sophie_four_low_coin_batch_08 : sophieFourLowCoinBatch 8 = true := by
  unfold sophieFourLowCoinBatch
  apply List.all_eq_true.mpr
  intro i hi
  have hBound : i < 5 := List.mem_range.mp hi
  have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4

#print axioms sophie_four_low_coin_batch_08

end OMA.Erdos1052Z11NineSophieFourBinaryResidues
