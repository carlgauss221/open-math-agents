import Erdos1052Z11NineOppositePairOccupiedBudgetKernel

namespace OMA.Erdos1052Z11NineOppositePairOccupiedBudget

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 18000

def oppositePairRowsPart05 : List OccupiedPairBudgetRow :=
  [⟨7243, false, 103, 205, 937, 2532⟩, ⟨7243, true, 102, 203, 935, 2532⟩, ⟨7321, false, 103,
   206, 944, 2558⟩, ⟨7321, true, 105, 208, 946, 2558⟩, ⟨7433, false, 103, 204, 955, 2595⟩,
   ⟨7433, true, 103, 206, 956, 2595⟩, ⟨7499, false, 103, 205, 962, 2617⟩, ⟨7499, true, 103,
   204, 962, 2617⟩, ⟨7529, false, 104, 206, 965, 2627⟩, ⟨7529, true, 103, 205, 965, 2627⟩]

theorem opposite_pair_rows_05_checked :
    oppositePairRowsPart05.all checkOccupiedPairBudgetRow = true := by decide +kernel

end OMA.Erdos1052Z11NineOppositePairOccupiedBudget
