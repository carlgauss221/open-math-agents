import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00601_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 314422407899058274303 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00601_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
