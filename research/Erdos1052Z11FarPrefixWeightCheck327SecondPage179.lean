import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1243_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 421232720687428272127
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 421232720687428272127]) 104 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1244_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 487300670404803166207
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 487300670404803166207]) 109 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1245_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 527497616439822516223
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 527497616439822516223]) 102 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1246_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 574669824898593973831
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 574669824898593973831]) 84 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1243_327
#print axioms far_prefix_second_numeric_1244_327
#print axioms far_prefix_second_numeric_1245_327
#print axioms far_prefix_second_numeric_1246_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
