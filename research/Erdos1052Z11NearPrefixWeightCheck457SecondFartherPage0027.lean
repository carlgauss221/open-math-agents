import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00138_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00139_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00138_457
#print axioms near_prefix_3_numeric_00139_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
