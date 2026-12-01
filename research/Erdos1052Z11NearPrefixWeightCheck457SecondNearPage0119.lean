import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00677_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00678_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00679_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 4380161736887551497871 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00680_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00681_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00677_457
#print axioms near_prefix_2_numeric_00678_457
#print axioms near_prefix_2_numeric_00679_457
#print axioms near_prefix_2_numeric_00680_457
#print axioms near_prefix_2_numeric_00681_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
