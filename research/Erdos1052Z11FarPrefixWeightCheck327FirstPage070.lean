import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_494_327 :
    farPrefixWeightCheck327 57541523965341613 2 7 3011361496229313396223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 383634630657928331263, 498650091216252698623, 3011361496229313396223]) 169 = true := by
  decide +kernel

theorem far_prefix_first_numeric_495_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 383634630657928331263, 527497616439822516223]) 160 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_494_327
#print axioms far_prefix_first_numeric_495_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
