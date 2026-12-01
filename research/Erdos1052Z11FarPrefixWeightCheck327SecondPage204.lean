import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1397_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 487300670404803166207
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 487300670404803166207]) 71 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1398_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 527497616439822516223
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 527497616439822516223]) 64 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1399_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 574669824898593973831
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 574669824898593973831]) 46 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1400_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 177917354031751407391
    (prefixProducts 57541523968855453 [62331255119565671263, 104485412229994807747, 117845041088275939327, 177917354031751407391]) 85 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1397_327
#print axioms far_prefix_second_numeric_1398_327
#print axioms far_prefix_second_numeric_1399_327
#print axioms far_prefix_second_numeric_1400_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
