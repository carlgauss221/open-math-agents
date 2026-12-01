import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01136_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01137_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01136_457
#print axioms near_prefix_2_numeric_01137_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
