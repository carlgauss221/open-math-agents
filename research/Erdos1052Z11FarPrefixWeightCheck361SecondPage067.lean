import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_444_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 314422407899058274303
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 314422407899058274303]) 27 = true := by
  decide +kernel

theorem far_prefix_second_numeric_445_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 342821937246779184127
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 342821937246779184127]) 18 = true := by
  decide +kernel

theorem far_prefix_second_numeric_446_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 383634630657928331263
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 383634630657928331263]) 66 = true := by
  decide +kernel

theorem far_prefix_second_numeric_447_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 421232720687428272127
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 421232720687428272127]) 31 = true := by
  decide +kernel

theorem far_prefix_second_numeric_448_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 487300670404803166207
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 487300670404803166207]) 36 = true := by
  decide +kernel

theorem far_prefix_second_numeric_449_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 527497616439822516223
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 527497616439822516223]) 29 = true := by
  decide +kernel

theorem far_prefix_second_numeric_450_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 574669824898593973831
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 574669824898593973831]) 11 = true := by
  decide +kernel

theorem far_prefix_second_numeric_451_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 117845041088275939327
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 104485412229994807747, 117845041088275939327]) 50 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_444_361
#print axioms far_prefix_second_numeric_445_361
#print axioms far_prefix_second_numeric_446_361
#print axioms far_prefix_second_numeric_447_361
#print axioms far_prefix_second_numeric_448_361
#print axioms far_prefix_second_numeric_449_361
#print axioms far_prefix_second_numeric_450_361
#print axioms far_prefix_second_numeric_451_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
