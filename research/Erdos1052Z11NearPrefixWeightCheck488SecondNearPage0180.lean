import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00843_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 574669824898593973831 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00844_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 574669824898593973831 1545350439897193424527 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00845_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 648147725985517666303 891203123142730227457 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00846_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 648147725985517666303 921302829984080986111 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00843_488
#print axioms near_prefix_2_numeric_00844_488
#print axioms near_prefix_2_numeric_00845_488
#print axioms near_prefix_2_numeric_00846_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
