import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01549_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 574669824898593973831 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01550_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 574669824898593973831 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01551_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 574669824898593973831 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01552_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 574669824898593973831 1149339649797187947661 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01549_457
#print axioms near_prefix_2_numeric_01550_457
#print axioms near_prefix_2_numeric_01551_457
#print axioms near_prefix_2_numeric_01552_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
