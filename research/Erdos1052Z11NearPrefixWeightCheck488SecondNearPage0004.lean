import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00014_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00015_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00014_488
#print axioms near_prefix_2_numeric_00015_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
