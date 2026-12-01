import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_235_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 648147725985517666303]) 79 = true := by
  decide +kernel

theorem far_prefix_first_numeric_236_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 842465452428012702013
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 842465452428012702013]) 42 = true := by
  decide +kernel

theorem far_prefix_first_numeric_237_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 921302829984080986111
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 921302829984080986111]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_238_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 935394667426513682431
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 935394667426513682431]) 69 = true := by
  decide +kernel

theorem far_prefix_first_numeric_239_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 942757631008264484863
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 942757631008264484863]) 52 = true := by
  decide +kernel

theorem far_prefix_first_numeric_240_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 314422407899058274303]) 27 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_235_361
#print axioms far_prefix_first_numeric_236_361
#print axioms far_prefix_first_numeric_237_361
#print axioms far_prefix_first_numeric_238_361
#print axioms far_prefix_first_numeric_239_361
#print axioms far_prefix_first_numeric_240_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
