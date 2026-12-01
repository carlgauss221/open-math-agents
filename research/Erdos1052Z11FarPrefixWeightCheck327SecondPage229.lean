import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1549_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 177917354031751407391
    (prefixProducts 57541523968855453 [70243201813508792023, 117845041088275939327, 177917354031751407391]) 81 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1549_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
