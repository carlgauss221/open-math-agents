import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00111_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 19606468684492554823507 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00112_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00111_488
#print axioms near_prefix_2_numeric_00112_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
