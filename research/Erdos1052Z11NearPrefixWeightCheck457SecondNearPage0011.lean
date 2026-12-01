import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00064_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00065_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10970302006087645134847 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00064_457
#print axioms near_prefix_2_numeric_00065_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
