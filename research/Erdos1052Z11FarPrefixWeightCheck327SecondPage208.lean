import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1422_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 177917354031751407391
    (prefixProducts 57541523968855453 [62331255119565671263, 104485412229994807747, 177917354031751407391]) 46 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1423_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 202913604079687311403
    (prefixProducts 57541523968855453 [62331255119565671263, 104485412229994807747, 202913604079687311403]) 43 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1422_327
#print axioms far_prefix_second_numeric_1423_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
