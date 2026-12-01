import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00039_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00040_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00041_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 39212932150208625594367 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00039_457
#print axioms near_prefix_2_numeric_00040_457
#print axioms near_prefix_2_numeric_00041_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
