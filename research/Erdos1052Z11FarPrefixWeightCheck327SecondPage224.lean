import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1524_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 222800780807521697791
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 222800780807521697791]) 74 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1525_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 314422407899058274303
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 314422407899058274303]) 60 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1526_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 342821937246779184127
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 342821937246779184127]) 51 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1527_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 383634630657928331263
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 383634630657928331263]) 99 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1528_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 421232720687428272127
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 421232720687428272127]) 64 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1529_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 487300670404803166207
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 487300670404803166207]) 69 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1530_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 527497616439822516223
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 527497616439822516223]) 62 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1524_327
#print axioms far_prefix_second_numeric_1525_327
#print axioms far_prefix_second_numeric_1526_327
#print axioms far_prefix_second_numeric_1527_327
#print axioms far_prefix_second_numeric_1528_327
#print axioms far_prefix_second_numeric_1529_327
#print axioms far_prefix_second_numeric_1530_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
