import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00437_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00438_457 : nearPrefixHeadCheck457 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 487300670404803166207 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00437_457
#print axioms near_prefix_3_numeric_00438_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
