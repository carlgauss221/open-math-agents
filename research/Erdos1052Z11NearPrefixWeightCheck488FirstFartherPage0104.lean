import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00571_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 177917354031751407391 314422407899058274303 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00572_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 177917354031751407391 342821937246779184127 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00571_488
#print axioms near_prefix_1_numeric_00572_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
