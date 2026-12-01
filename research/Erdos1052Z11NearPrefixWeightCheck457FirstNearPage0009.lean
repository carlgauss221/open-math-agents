import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00026_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00027_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 111400390403704158943 4633559988187553595391 6586324892829310687651 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00026_457
#print axioms near_prefix_0_numeric_00027_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
