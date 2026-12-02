import Erdos1052Z11NineSophieSecondWeightResidueKernel

namespace OMA.Erdos1052Z11NineSophieSecondWeightResidues

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 10000

private theorem checked0 : sophieSecondWeightWindow 47920 512 = true := by
  decide +kernel

private theorem checked1 : sophieSecondWeightWindow 48432 512 = true := by
  decide +kernel

private theorem checked2 : sophieSecondWeightWindow 48944 512 = true := by
  decide +kernel

private theorem checked3 : sophieSecondWeightWindow 49456 512 = true := by
  decide +kernel

private theorem checked4 : sophieSecondWeightWindow 49968 512 = true := by
  decide +kernel

private theorem checked5 : sophieSecondWeightWindow 50480 512 = true := by
  decide +kernel

private theorem checked6 : sophieSecondWeightWindow 50992 512 = true := by
  decide +kernel

private theorem checked7 : sophieSecondWeightWindow 51504 512 = true := by
  decide +kernel

private theorem checked8 : sophieSecondWeightWindow 52016 512 = true := by
  decide +kernel

private theorem checked9 : sophieSecondWeightWindow 52528 512 = true := by
  decide +kernel

theorem sophie_second_weight_tail : sophieSecondWeightWindow 53040 379 = true := by
  decide +kernel

theorem sophie_second_weight_batch_07 : sophieSecondWeightBatch 7 = true := by
  unfold sophieSecondWeightBatch
  apply List.all_eq_true.mpr
  intro i hi
  have hBound : i < 10 := List.mem_range.mp hi
  have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

#print axioms sophie_second_weight_batch_07

end OMA.Erdos1052Z11NineSophieSecondWeightResidues
