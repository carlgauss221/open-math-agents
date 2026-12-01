import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_210_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 498650091216252698623]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_211_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 527497616439822516223]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_212_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 574669824898593973831]) 50 = true := by
  decide +kernel

theorem far_prefix_first_numeric_213_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 648147725985517666303]) 85 = true := by
  decide +kernel

theorem far_prefix_first_numeric_214_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 842465452428012702013
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 842465452428012702013]) 48 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_210_327
#print axioms far_prefix_first_numeric_211_327
#print axioms far_prefix_first_numeric_212_327
#print axioms far_prefix_first_numeric_213_327
#print axioms far_prefix_first_numeric_214_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
