import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_360_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 202913604079687311403]) 8 = true := by
  decide +kernel

theorem far_prefix_first_numeric_361_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 222800780807521697791, 314422407899058274303]) 58 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_360_361
#print axioms far_prefix_first_numeric_361_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
