import Erdos1052Z11NineOppositePairOccupiedBudgetKernel

namespace OMA.Erdos1052Z11NineOppositePairOccupiedBudget

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 18000

def oppositePairRowsPart02 : List OccupiedPairBudgetRow :=
  [⟨6067, false, 103, 205, 824, 2140⟩, ⟨6067, true, 102, 204, 822, 2140⟩, ⟨6163, false, 103,
   206, 833, 2172⟩, ⟨6163, true, 103, 206, 833, 2172⟩, ⟨6299, false, 103, 206, 846, 2217⟩,
   ⟨6299, true, 102, 204, 844, 2217⟩, ⟨6323, false, 103, 206, 849, 2225⟩, ⟨6323, true, 103,
   205, 847, 2225⟩, ⟨6529, false, 102, 203, 867, 2294⟩, ⟨6529, true, 103, 206, 868, 2294⟩]

theorem opposite_pair_rows_02_checked :
    oppositePairRowsPart02.all checkOccupiedPairBudgetRow = true := by decide +kernel

end OMA.Erdos1052Z11NineOppositePairOccupiedBudget
