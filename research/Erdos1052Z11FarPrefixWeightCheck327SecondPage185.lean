import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1274_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 421232720687428272127
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 421232720687428272127]) 65 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1275_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 487300670404803166207
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 487300670404803166207]) 70 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1276_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 527497616439822516223
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 527497616439822516223]) 63 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1277_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 574669824898593973831
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 574669824898593973831]) 45 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1278_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 421232720687428272127
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 104485412229994807747, 117845041088275939327, 421232720687428272127]) 107 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1279_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 487300670404803166207
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 104485412229994807747, 117845041088275939327, 487300670404803166207]) 112 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1280_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 527497616439822516223
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 104485412229994807747, 117845041088275939327, 527497616439822516223]) 105 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1281_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 574669824898593973831
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 104485412229994807747, 117845041088275939327, 574669824898593973831]) 87 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1274_327
#print axioms far_prefix_second_numeric_1275_327
#print axioms far_prefix_second_numeric_1276_327
#print axioms far_prefix_second_numeric_1277_327
#print axioms far_prefix_second_numeric_1278_327
#print axioms far_prefix_second_numeric_1279_327
#print axioms far_prefix_second_numeric_1280_327
#print axioms far_prefix_second_numeric_1281_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
