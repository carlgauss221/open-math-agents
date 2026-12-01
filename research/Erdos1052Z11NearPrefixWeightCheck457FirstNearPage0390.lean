import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_02264_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 842465452428012702013 = true := by
  decide +kernel

theorem near_prefix_0_numeric_02265_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_0_numeric_02266_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_02264_457
#print axioms near_prefix_0_numeric_02265_457
#print axioms near_prefix_0_numeric_02266_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
