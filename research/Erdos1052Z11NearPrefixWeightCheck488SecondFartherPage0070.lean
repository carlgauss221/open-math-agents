import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00364_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 177917354031751407391 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00365_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 177917354031751407391 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00366_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 177917354031751407391 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00367_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 202913604079687311403 222800780807521697791 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00364_488
#print axioms near_prefix_3_numeric_00365_488
#print axioms near_prefix_3_numeric_00366_488
#print axioms near_prefix_3_numeric_00367_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
