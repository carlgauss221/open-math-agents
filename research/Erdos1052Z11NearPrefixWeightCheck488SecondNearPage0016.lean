import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00072_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 10970302006087645134847 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00073_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 17383762203182467708417 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00074_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 18505519322966204489971 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00075_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 19606468684492554823507 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00076_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 27869410607018449829887 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00072_488
#print axioms near_prefix_2_numeric_00073_488
#print axioms near_prefix_2_numeric_00074_488
#print axioms near_prefix_2_numeric_00075_488
#print axioms near_prefix_2_numeric_00076_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
