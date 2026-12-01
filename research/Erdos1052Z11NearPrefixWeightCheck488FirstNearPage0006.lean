import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00028_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00029_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 111400390403704158943 8439961874473915773151 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00028_488
#print axioms near_prefix_0_numeric_00029_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
