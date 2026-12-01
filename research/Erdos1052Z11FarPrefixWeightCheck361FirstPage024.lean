import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_188_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 527497616439822516223]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_189_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 574669824898593973831]) 50 = true := by
  decide +kernel

theorem far_prefix_first_numeric_190_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 648147725985517666303]) 85 = true := by
  decide +kernel

theorem far_prefix_first_numeric_191_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 842465452428012702013
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 842465452428012702013]) 48 = true := by
  decide +kernel

theorem far_prefix_first_numeric_192_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 921302829984080986111
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 921302829984080986111]) 69 = true := by
  decide +kernel

theorem far_prefix_first_numeric_193_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 935394667426513682431
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 935394667426513682431]) 75 = true := by
  decide +kernel

theorem far_prefix_first_numeric_194_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 942757631008264484863
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 942757631008264484863]) 58 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_188_361
#print axioms far_prefix_first_numeric_189_361
#print axioms far_prefix_first_numeric_190_361
#print axioms far_prefix_first_numeric_191_361
#print axioms far_prefix_first_numeric_192_361
#print axioms far_prefix_first_numeric_193_361
#print axioms far_prefix_first_numeric_194_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
