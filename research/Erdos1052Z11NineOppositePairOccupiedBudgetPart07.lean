import Erdos1052Z11NineOppositePairOccupiedBudgetKernel

namespace OMA.Erdos1052Z11NineOppositePairOccupiedBudget

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 18000

def oppositePairRowsPart07 : List OccupiedPairBudgetRow :=
  [⟨8089, false, 102, 203, 1017, 2814⟩, ⟨8089, true, 103, 205, 1019, 2814⟩, ⟨8171, false, 103,
   205, 1026, 2841⟩, ⟨8171, true, 102, 204, 1024, 2841⟩, ⟨8377, false, 103, 205, 1046, 2910⟩,
   ⟨8377, true, 103, 205, 1047, 2910⟩]

theorem opposite_pair_rows_07_checked :
    oppositePairRowsPart07.all checkOccupiedPairBudgetRow = true := by decide +kernel

end OMA.Erdos1052Z11NineOppositePairOccupiedBudget
