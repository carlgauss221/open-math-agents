import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1299_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 177917354031751407391
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 104485412229994807747, 177917354031751407391]) 50 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1300_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 104485412229994807747, 202913604079687311403]) 47 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1299_327
#print axioms far_prefix_second_numeric_1300_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
