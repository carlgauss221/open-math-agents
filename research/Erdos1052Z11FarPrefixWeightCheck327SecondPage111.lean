import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_778_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 222800780807521697791, 383634630657928331263]) 131 = true := by
  decide +kernel

theorem far_prefix_second_numeric_779_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 222800780807521697791, 421232720687428272127]) 96 = true := by
  decide +kernel

theorem far_prefix_second_numeric_780_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 222800780807521697791, 487300670404803166207]) 101 = true := by
  decide +kernel

theorem far_prefix_second_numeric_781_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 222800780807521697791, 527497616439822516223]) 94 = true := by
  decide +kernel

theorem far_prefix_second_numeric_782_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 222800780807521697791, 574669824898593973831]) 76 = true := by
  decide +kernel

theorem far_prefix_second_numeric_783_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 648147725985517666303
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 222800780807521697791, 648147725985517666303]) 111 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_778_327
#print axioms far_prefix_second_numeric_779_327
#print axioms far_prefix_second_numeric_780_327
#print axioms far_prefix_second_numeric_781_327
#print axioms far_prefix_second_numeric_782_327
#print axioms far_prefix_second_numeric_783_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
