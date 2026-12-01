import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_314_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 383634630657928331263]) 104 = true := by
  decide +kernel

theorem far_prefix_second_numeric_315_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 421232720687428272127]) 69 = true := by
  decide +kernel

theorem far_prefix_second_numeric_316_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 487300670404803166207]) 74 = true := by
  decide +kernel

theorem far_prefix_second_numeric_317_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 527497616439822516223]) 67 = true := by
  decide +kernel

theorem far_prefix_second_numeric_318_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 574669824898593973831]) 49 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_314_361
#print axioms far_prefix_second_numeric_315_361
#print axioms far_prefix_second_numeric_316_361
#print axioms far_prefix_second_numeric_317_361
#print axioms far_prefix_second_numeric_318_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
