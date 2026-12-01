import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_033_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 942757631008264484863
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 70243201813508792023, 942757631008264484863]) 56 = true := by
  decide +kernel

theorem far_prefix_first_numeric_034_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 1197513616878056488663
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 70243201813508792023, 1197513616878056488663]) 48 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_033_327
#print axioms far_prefix_first_numeric_034_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
