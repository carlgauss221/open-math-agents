import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_481_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 222800780807521697791
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 222800780807521697791]) 42 = true := by
  decide +kernel

theorem far_prefix_second_numeric_482_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 314422407899058274303
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 314422407899058274303]) 28 = true := by
  decide +kernel

theorem far_prefix_second_numeric_483_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 342821937246779184127
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 342821937246779184127]) 19 = true := by
  decide +kernel

theorem far_prefix_second_numeric_484_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 383634630657928331263
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 383634630657928331263]) 67 = true := by
  decide +kernel

theorem far_prefix_second_numeric_485_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 421232720687428272127
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 421232720687428272127]) 32 = true := by
  decide +kernel

theorem far_prefix_second_numeric_486_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 487300670404803166207
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 487300670404803166207]) 37 = true := by
  decide +kernel

theorem far_prefix_second_numeric_487_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 527497616439822516223
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 527497616439822516223]) 30 = true := by
  decide +kernel

theorem far_prefix_second_numeric_488_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 574669824898593973831
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 574669824898593973831]) 12 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_481_361
#print axioms far_prefix_second_numeric_482_361
#print axioms far_prefix_second_numeric_483_361
#print axioms far_prefix_second_numeric_484_361
#print axioms far_prefix_second_numeric_485_361
#print axioms far_prefix_second_numeric_486_361
#print axioms far_prefix_second_numeric_487_361
#print axioms far_prefix_second_numeric_488_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
