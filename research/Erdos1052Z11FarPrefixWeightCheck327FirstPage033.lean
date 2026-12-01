import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_163_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 222800780807521697791, 421232720687428272127]) 103 = true := by
  decide +kernel

theorem far_prefix_first_numeric_164_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 222800780807521697791, 487300670404803166207]) 108 = true := by
  decide +kernel

theorem far_prefix_first_numeric_165_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 222800780807521697791, 498650091216252698623]) 101 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_163_327
#print axioms far_prefix_first_numeric_164_327
#print axioms far_prefix_first_numeric_165_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
