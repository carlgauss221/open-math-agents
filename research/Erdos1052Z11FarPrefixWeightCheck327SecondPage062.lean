import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_428_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 314422407899058274303]) 66 = true := by
  decide +kernel

theorem far_prefix_second_numeric_429_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 342821937246779184127]) 57 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_428_327
#print axioms far_prefix_second_numeric_429_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
