import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1307_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 111400390403704158943, 177917354031751407391]) 51 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1308_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 111400390403704158943, 202913604079687311403]) 48 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1309_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 111400390403704158943, 222800780807521697791, 314422407899058274303]) 98 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1307_327
#print axioms far_prefix_first_numeric_1308_327
#print axioms far_prefix_first_numeric_1309_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
