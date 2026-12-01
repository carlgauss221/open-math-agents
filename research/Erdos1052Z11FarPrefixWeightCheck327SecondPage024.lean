import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_115_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 383634630657928331263, 487300670404803166207]) 130 = true := by
  decide +kernel

theorem far_prefix_second_numeric_116_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 383634630657928331263, 527497616439822516223]) 123 = true := by
  decide +kernel

theorem far_prefix_second_numeric_117_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 383634630657928331263, 574669824898593973831]) 105 = true := by
  decide +kernel

theorem far_prefix_second_numeric_118_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 648147725985517666303
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 383634630657928331263, 648147725985517666303]) 140 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_115_327
#print axioms far_prefix_second_numeric_116_327
#print axioms far_prefix_second_numeric_117_327
#print axioms far_prefix_second_numeric_118_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
