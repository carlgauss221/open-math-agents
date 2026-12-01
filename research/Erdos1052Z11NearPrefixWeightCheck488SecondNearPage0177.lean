import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00830_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 527497616439822516223 891203123142730227457 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00831_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 527497616439822516223 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00832_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 527497616439822516223 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00830_488
#print axioms near_prefix_2_numeric_00831_488
#print axioms near_prefix_2_numeric_00832_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
