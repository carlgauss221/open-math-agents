import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00015_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 10953302443211727306751 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00016_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 18505519322966204489971 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00015_457
#print axioms near_prefix_0_numeric_00016_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
