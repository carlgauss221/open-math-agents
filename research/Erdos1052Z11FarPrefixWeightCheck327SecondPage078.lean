import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_511_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 487300670404803166207]) 72 = true := by
  decide +kernel

theorem far_prefix_second_numeric_512_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 527497616439822516223]) 65 = true := by
  decide +kernel

theorem far_prefix_second_numeric_513_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 574669824898593973831]) 47 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_511_327
#print axioms far_prefix_second_numeric_512_327
#print axioms far_prefix_second_numeric_513_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
