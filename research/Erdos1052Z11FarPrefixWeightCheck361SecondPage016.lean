import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_116_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 383634630657928331263, 487300670404803166207]) 133 = true := by
  decide +kernel

theorem far_prefix_second_numeric_117_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 383634630657928331263, 527497616439822516223]) 126 = true := by
  decide +kernel

theorem far_prefix_second_numeric_118_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 383634630657928331263, 574669824898593973831]) 108 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_116_361
#print axioms far_prefix_second_numeric_117_361
#print axioms far_prefix_second_numeric_118_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
