import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00492_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 104485412229994807747 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00493_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 104485412229994807747 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00494_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 104485412229994807747 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00495_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 104485412229994807747 648147725985517666303 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00492_457
#print axioms near_prefix_3_numeric_00493_457
#print axioms near_prefix_3_numeric_00494_457
#print axioms near_prefix_3_numeric_00495_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
