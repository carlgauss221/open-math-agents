import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_207_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 2190080839788595206463
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 383634630657928331263, 2190080839788595206463]) 111 = true := by
  decide +kernel

theorem far_prefix_first_numeric_208_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 421232720687428272127]) 70 = true := by
  decide +kernel

theorem far_prefix_first_numeric_209_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 487300670404803166207]) 75 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_207_327
#print axioms far_prefix_first_numeric_208_327
#print axioms far_prefix_first_numeric_209_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
