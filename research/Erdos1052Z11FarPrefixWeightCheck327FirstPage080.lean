import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_563_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 648147725985517666303]) 119 = true := by
  decide +kernel

theorem far_prefix_first_numeric_564_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 842465452428012702013
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 842465452428012702013]) 82 = true := by
  decide +kernel

theorem far_prefix_first_numeric_565_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 921302829984080986111
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 921302829984080986111]) 103 = true := by
  decide +kernel

theorem far_prefix_first_numeric_566_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 935394667426513682431
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 935394667426513682431]) 109 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_563_327
#print axioms far_prefix_first_numeric_564_327
#print axioms far_prefix_first_numeric_565_327
#print axioms far_prefix_first_numeric_566_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
