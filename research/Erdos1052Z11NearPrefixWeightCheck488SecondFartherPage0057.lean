import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00313_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 104485412229994807747 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00314_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 104485412229994807747 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00315_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 104485412229994807747 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00316_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 104485412229994807747 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00317_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00313_488
#print axioms near_prefix_3_numeric_00314_488
#print axioms near_prefix_3_numeric_00315_488
#print axioms near_prefix_3_numeric_00316_488
#print axioms near_prefix_3_numeric_00317_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
