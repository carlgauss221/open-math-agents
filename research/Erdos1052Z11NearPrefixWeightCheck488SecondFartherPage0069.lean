import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00361_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 177917354031751407391 314422407899058274303 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00362_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 177917354031751407391 342821937246779184127 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00363_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 177917354031751407391 383634630657928331263 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00361_488
#print axioms near_prefix_3_numeric_00362_488
#print axioms near_prefix_3_numeric_00363_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
