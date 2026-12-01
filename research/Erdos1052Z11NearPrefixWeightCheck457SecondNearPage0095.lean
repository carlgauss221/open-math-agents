import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00508_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00509_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00510_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 4380161736887551497871 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00511_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00512_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00508_457
#print axioms near_prefix_2_numeric_00509_457
#print axioms near_prefix_2_numeric_00510_457
#print axioms near_prefix_2_numeric_00511_457
#print axioms near_prefix_2_numeric_00512_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
