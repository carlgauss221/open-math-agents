import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1233_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 487300670404803166207
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 383634630657928331263, 487300670404803166207]) 167 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1234_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 527497616439822516223
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 383634630657928331263, 527497616439822516223]) 160 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1233_327
#print axioms far_prefix_second_numeric_1234_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
