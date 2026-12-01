import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_145_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 487300670404803166207]) 72 = true := by
  decide +kernel

theorem far_prefix_first_numeric_146_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 498650091216252698623]) 65 = true := by
  decide +kernel

theorem far_prefix_first_numeric_147_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 527497616439822516223]) 65 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_145_327
#print axioms far_prefix_first_numeric_146_327
#print axioms far_prefix_first_numeric_147_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
