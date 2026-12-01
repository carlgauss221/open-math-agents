import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2704_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 117845041088275939327, 202913604079687311403]) 84 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2705_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 117845041088275939327, 222800780807521697791]) 115 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2706_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 117845041088275939327, 314422407899058274303]) 101 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2704_327
#print axioms far_prefix_first_numeric_2705_327
#print axioms far_prefix_first_numeric_2706_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
