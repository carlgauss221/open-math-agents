import Erdos1052Z11NineOppositePairOccupiedBudgetKernel

namespace OMA.Erdos1052Z11NineOppositePairOccupiedBudget

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 18000

def oppositePairRowsPart03 : List OccupiedPairBudgetRow :=
  [⟨6553, false, 103, 205, 870, 2302⟩, ⟨6553, true, 103, 206, 870, 2302⟩, ⟨6563, false, 103,
   205, 871, 2305⟩, ⟨6563, true, 103, 206, 871, 2305⟩, ⟨6569, false, 104, 206, 872, 2307⟩,
   ⟨6569, true, 103, 206, 873, 2307⟩, ⟨6619, false, 103, 206, 877, 2324⟩, ⟨6619, true, 102,
   204, 875, 2324⟩, ⟨6689, false, 102, 204, 882, 2347⟩, ⟨6689, true, 104, 206, 884, 2347⟩]

theorem opposite_pair_rows_03_checked :
    oppositePairRowsPart03.all checkOccupiedPairBudgetRow = true := by decide +kernel

end OMA.Erdos1052Z11NineOppositePairOccupiedBudget
