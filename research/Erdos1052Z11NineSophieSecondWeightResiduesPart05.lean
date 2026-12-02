import Erdos1052Z11NineSophieSecondWeightResidueKernel

namespace OMA.Erdos1052Z11NineSophieSecondWeightResidues

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 10000

private theorem checked0 : sophieSecondWeightWindow 35632 512 = true := by
  decide +kernel

private theorem checked1 : sophieSecondWeightWindow 36144 512 = true := by
  decide +kernel

private theorem checked2 : sophieSecondWeightWindow 36656 512 = true := by
  decide +kernel

private theorem checked3 : sophieSecondWeightWindow 37168 512 = true := by
  decide +kernel

private theorem checked4 : sophieSecondWeightWindow 37680 512 = true := by
  decide +kernel

private theorem checked5 : sophieSecondWeightWindow 38192 512 = true := by
  decide +kernel

private theorem checked6 : sophieSecondWeightWindow 38704 512 = true := by
  decide +kernel

private theorem checked7 : sophieSecondWeightWindow 39216 512 = true := by
  decide +kernel

private theorem checked8 : sophieSecondWeightWindow 39728 512 = true := by
  decide +kernel

private theorem checked9 : sophieSecondWeightWindow 40240 512 = true := by
  decide +kernel

private theorem checked10 : sophieSecondWeightWindow 40752 512 = true := by
  decide +kernel

private theorem checked11 : sophieSecondWeightWindow 41264 512 = true := by
  decide +kernel

theorem sophie_second_weight_batch_05 : sophieSecondWeightBatch 5 = true := by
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

#print axioms sophie_second_weight_batch_05

end OMA.Erdos1052Z11NineSophieSecondWeightResidues
