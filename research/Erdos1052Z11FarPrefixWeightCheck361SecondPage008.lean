import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_072_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 383634630657928331263]) 68 = true := by
  decide +kernel

theorem far_prefix_second_numeric_073_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 421232720687428272127]) 33 = true := by
  decide +kernel

theorem far_prefix_second_numeric_074_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 487300670404803166207]) 38 = true := by
  decide +kernel

theorem far_prefix_second_numeric_075_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 527497616439822516223]) 31 = true := by
  decide +kernel

theorem far_prefix_second_numeric_076_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 574669824898593973831]) 13 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_072_361
#print axioms far_prefix_second_numeric_073_361
#print axioms far_prefix_second_numeric_074_361
#print axioms far_prefix_second_numeric_075_361
#print axioms far_prefix_second_numeric_076_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
