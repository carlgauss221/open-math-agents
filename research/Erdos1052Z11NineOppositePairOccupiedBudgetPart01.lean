import Erdos1052Z11NineOppositePairOccupiedBudgetKernel

namespace OMA.Erdos1052Z11NineOppositePairOccupiedBudget

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 18000

def oppositePairRowsPart01 : List OccupiedPairBudgetRow :=
  [⟨5419, false, 103, 205, 761, 1924⟩, ⟨5419, true, 103, 205, 761, 1924⟩, ⟨5801, false, 102,
   203, 796, 2051⟩, ⟨5801, true, 103, 205, 798, 2051⟩, ⟨5827, false, 103, 205, 800, 2060⟩,
   ⟨5827, true, 102, 204, 799, 2060⟩, ⟨5939, false, 104, 206, 812, 2097⟩, ⟨5939, true, 102,
   204, 809, 2097⟩, ⟨6011, false, 103, 205, 818, 2121⟩, ⟨6011, true, 103, 206, 817, 2121⟩]

theorem opposite_pair_rows_01_checked :
    oppositePairRowsPart01.all checkOccupiedPairBudgetRow = true := by decide +kernel

end OMA.Erdos1052Z11NineOppositePairOccupiedBudget
