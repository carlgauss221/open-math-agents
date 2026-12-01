import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_161_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 177917354031751407391]) 52 = true := by
  decide +kernel

theorem far_prefix_first_numeric_162_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 202913604079687311403]) 49 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_161_327
#print axioms far_prefix_first_numeric_162_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
