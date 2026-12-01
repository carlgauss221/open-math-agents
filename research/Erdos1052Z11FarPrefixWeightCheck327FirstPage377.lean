import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2647_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 202913604079687311403
    (prefixProducts 57541523965341613 [70243201813508792023, 117845041088275939327, 202913604079687311403]) 78 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2648_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [70243201813508792023, 117845041088275939327, 222800780807521697791]) 109 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2647_327
#print axioms far_prefix_first_numeric_2648_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
