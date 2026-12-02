import Erdos1052Z11NineSophieSecondWeightResidueKernel

namespace OMA.Erdos1052Z11NineSophieSecondWeightResidues

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 10000

private theorem checked0 : sophieSecondWeightWindow 41776 512 = true := by
  decide +kernel

private theorem checked1 : sophieSecondWeightWindow 42288 512 = true := by
  decide +kernel

private theorem checked2 : sophieSecondWeightWindow 42800 512 = true := by
  decide +kernel

private theorem checked3 : sophieSecondWeightWindow 43312 512 = true := by
  decide +kernel

private theorem checked4 : sophieSecondWeightWindow 43824 512 = true := by
  decide +kernel

private theorem checked5 : sophieSecondWeightWindow 44336 512 = true := by
  decide +kernel

private theorem checked6 : sophieSecondWeightWindow 44848 512 = true := by
  decide +kernel

private theorem checked7 : sophieSecondWeightWindow 45360 512 = true := by
  decide +kernel

private theorem checked8 : sophieSecondWeightWindow 45872 512 = true := by
  decide +kernel

private theorem checked9 : sophieSecondWeightWindow 46384 512 = true := by
  decide +kernel

private theorem checked10 : sophieSecondWeightWindow 46896 512 = true := by
  decide +kernel

private theorem checked11 : sophieSecondWeightWindow 47408 512 = true := by
  decide +kernel

theorem sophie_second_weight_batch_06 : sophieSecondWeightBatch 6 = true := by
  unfold sophieSecondWeightBatch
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

#print axioms sophie_second_weight_batch_06

end OMA.Erdos1052Z11NineSophieSecondWeightResidues
