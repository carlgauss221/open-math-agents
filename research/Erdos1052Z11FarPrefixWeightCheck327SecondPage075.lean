import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_489_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 383634630657928331263, 421232720687428272127]) 125 = true := by
  decide +kernel

theorem far_prefix_second_numeric_490_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 383634630657928331263, 487300670404803166207]) 130 = true := by
  decide +kernel

theorem far_prefix_second_numeric_491_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 383634630657928331263, 527497616439822516223]) 123 = true := by
  decide +kernel

theorem far_prefix_second_numeric_492_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 383634630657928331263, 574669824898593973831]) 105 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_489_327
#print axioms far_prefix_second_numeric_490_327
#print axioms far_prefix_second_numeric_491_327
#print axioms far_prefix_second_numeric_492_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
