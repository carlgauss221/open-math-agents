import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00039_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00040_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 111400390403704158943 8439961874473915773151 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00039_457
#print axioms near_prefix_0_numeric_00040_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
