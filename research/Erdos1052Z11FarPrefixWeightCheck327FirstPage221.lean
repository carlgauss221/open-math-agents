import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1618_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 177917354031751407391, 222800780807521697791]) 114 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1619_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 177917354031751407391, 314422407899058274303]) 100 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1620_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 177917354031751407391, 342821937246779184127]) 91 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1618_327
#print axioms far_prefix_first_numeric_1619_327
#print axioms far_prefix_first_numeric_1620_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
