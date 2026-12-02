import Erdos1052Z11NineOppositePairOccupiedBudgetKernel

namespace OMA.Erdos1052Z11NineOppositePairOccupiedBudget

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 18000

def oppositePairRowsPart04 : List OccupiedPairBudgetRow :=
  [⟨6691, false, 103, 205, 884, 2348⟩, ⟨6691, true, 103, 205, 883, 2348⟩, ⟨6907, false, 103,
   205, 906, 2420⟩, ⟨6907, true, 103, 204, 904, 2420⟩, ⟨6961, false, 104, 207, 910, 2438⟩,
   ⟨6961, true, 104, 206, 911, 2438⟩, ⟨7211, false, 104, 206, 935, 2521⟩, ⟨7211, true, 103,
   205, 933, 2521⟩, ⟨7219, false, 103, 205, 934, 2524⟩, ⟨7219, true, 103, 205, 934, 2524⟩]

theorem opposite_pair_rows_04_checked :
    oppositePairRowsPart04.all checkOccupiedPairBudgetRow = true := by decide +kernel

end OMA.Erdos1052Z11NineOppositePairOccupiedBudget
