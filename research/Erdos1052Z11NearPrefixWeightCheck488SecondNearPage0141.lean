import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00691_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 342821937246779184127 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00692_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 342821937246779184127 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00693_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 342821937246779184127 1197513616878056488663 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00691_488
#print axioms near_prefix_2_numeric_00692_488
#print axioms near_prefix_2_numeric_00693_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
