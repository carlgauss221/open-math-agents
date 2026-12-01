import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_080_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 842465452428012702013
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 842465452428012702013]) 47 = true := by
  decide +kernel

theorem far_prefix_first_numeric_081_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 921302829984080986111
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 921302829984080986111]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_082_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 935394667426513682431
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 935394667426513682431]) 74 = true := by
  decide +kernel

theorem far_prefix_first_numeric_083_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 942757631008264484863
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 942757631008264484863]) 57 = true := by
  decide +kernel

theorem far_prefix_first_numeric_084_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 1197513616878056488663
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 1197513616878056488663]) 49 = true := by
  decide +kernel

theorem far_prefix_first_numeric_085_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 1360574061077725959937
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 1360574061077725959937]) 47 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_080_327
#print axioms far_prefix_first_numeric_081_327
#print axioms far_prefix_first_numeric_082_327
#print axioms far_prefix_first_numeric_083_327
#print axioms far_prefix_first_numeric_084_327
#print axioms far_prefix_first_numeric_085_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
