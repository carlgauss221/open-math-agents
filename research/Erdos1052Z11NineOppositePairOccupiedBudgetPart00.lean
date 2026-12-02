import Erdos1052Z11NineOppositePairOccupiedBudgetKernel

namespace OMA.Erdos1052Z11NineOppositePairOccupiedBudget

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 18000

def oppositePairRowsPart00 : List OccupiedPairBudgetRow :=
  [⟨4657, false, 97, 192, 673, 1663⟩, ⟨4657, true, 97, 193, 674, 1663⟩, ⟨5081, false, 103,
   204, 728, 1811⟩, ⟨5081, true, 103, 206, 728, 1811⟩, ⟨5147, false, 104, 206, 736, 1833⟩,
   ⟨5147, true, 103, 205, 734, 1833⟩, ⟨5227, false, 103, 205, 743, 1860⟩, ⟨5227, true, 103,
   205, 742, 1860⟩, ⟨5323, false, 103, 205, 752, 1892⟩, ⟨5323, true, 102, 204, 751, 1892⟩]

theorem opposite_pair_rows_00_checked :
    oppositePairRowsPart00.all checkOccupiedPairBudgetRow = true := by decide +kernel

end OMA.Erdos1052Z11NineOppositePairOccupiedBudget
