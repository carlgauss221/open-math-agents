import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01138_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01139_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 891203123142730227457 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01140_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01141_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01138_457
#print axioms near_prefix_2_numeric_01139_457
#print axioms near_prefix_2_numeric_01140_457
#print axioms near_prefix_2_numeric_01141_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
