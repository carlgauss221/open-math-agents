import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01272_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01273_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01274_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 891203123142730227457 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01275_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 921302829984080986111 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01272_457
#print axioms near_prefix_2_numeric_01273_457
#print axioms near_prefix_2_numeric_01274_457
#print axioms near_prefix_2_numeric_01275_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
