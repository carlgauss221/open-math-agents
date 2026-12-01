import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_183_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 2450808588881491496767
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 222800780807521697791, 2450808588881491496767]) 86 = true := by
  decide +kernel

theorem far_prefix_first_numeric_184_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 2721148123422585257983
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 222800780807521697791, 2721148123422585257983]) 113 = true := by
  decide +kernel

theorem far_prefix_first_numeric_185_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 3011361496229313396223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 222800780807521697791, 3011361496229313396223]) 89 = true := by
  decide +kernel

theorem far_prefix_first_numeric_186_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 314422407899058274303]) 66 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_183_327
#print axioms far_prefix_first_numeric_184_327
#print axioms far_prefix_first_numeric_185_327
#print axioms far_prefix_first_numeric_186_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
