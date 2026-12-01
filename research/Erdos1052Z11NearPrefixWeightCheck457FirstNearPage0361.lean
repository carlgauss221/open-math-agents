import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_02152_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 383634630657928331263 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_0_numeric_02153_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 383634630657928331263 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_02152_457
#print axioms near_prefix_0_numeric_02153_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
