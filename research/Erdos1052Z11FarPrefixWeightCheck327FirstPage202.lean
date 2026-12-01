import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1540_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 117845041088275939327, 222800780807521697791, 383634630657928331263]) 169 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1541_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 117845041088275939327, 222800780807521697791, 421232720687428272127]) 134 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1540_327
#print axioms far_prefix_first_numeric_1541_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
