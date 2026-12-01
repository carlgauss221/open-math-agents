import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_189_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 383634630657928331263, 487300670404803166207]) 133 = true := by
  decide +kernel

theorem far_prefix_first_numeric_190_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 383634630657928331263, 498650091216252698623]) 126 = true := by
  decide +kernel

theorem far_prefix_first_numeric_191_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 383634630657928331263, 527497616439822516223]) 126 = true := by
  decide +kernel

theorem far_prefix_first_numeric_192_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 383634630657928331263, 574669824898593973831]) 108 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_189_327
#print axioms far_prefix_first_numeric_190_327
#print axioms far_prefix_first_numeric_191_327
#print axioms far_prefix_first_numeric_192_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
