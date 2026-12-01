import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01614_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 13479447061990845223993 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01615_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01616_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01614_457
#print axioms near_prefix_0_numeric_01615_457
#print axioms near_prefix_0_numeric_01616_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
