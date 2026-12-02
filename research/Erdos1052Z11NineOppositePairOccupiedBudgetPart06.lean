import Erdos1052Z11NineOppositePairOccupiedBudgetKernel

namespace OMA.Erdos1052Z11NineOppositePairOccupiedBudget

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 18000

def oppositePairRowsPart06 : List OccupiedPairBudgetRow :=
  [⟨7561, false, 103, 205, 967, 2638⟩, ⟨7561, true, 103, 206, 967, 2638⟩, ⟨7691, false, 103,
   205, 981, 2681⟩, ⟨7691, true, 102, 203, 979, 2681⟩, ⟨7699, false, 103, 205, 982, 2684⟩,
   ⟨7699, true, 102, 204, 979, 2684⟩, ⟨7817, false, 102, 204, 991, 2723⟩, ⟨7817, true, 103,
   205, 992, 2723⟩, ⟨7873, false, 102, 204, 996, 2742⟩, ⟨7873, true, 103, 205, 998, 2742⟩]

theorem opposite_pair_rows_06_checked :
    oppositePairRowsPart06.all checkOccupiedPairBudgetRow = true := by decide +kernel

end OMA.Erdos1052Z11NineOppositePairOccupiedBudget
