import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00285_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 177917354031751407391 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00286_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 177917354031751407391 1534538522631621049663 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00285_488
#print axioms near_prefix_2_numeric_00286_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
