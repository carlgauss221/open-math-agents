import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_682_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 117845041088275939327, 222800780807521697791, 421232720687428272127]) 135 = true := by
  decide +kernel

theorem far_prefix_second_numeric_683_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 117845041088275939327, 222800780807521697791, 487300670404803166207]) 140 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_682_327
#print axioms far_prefix_second_numeric_683_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
