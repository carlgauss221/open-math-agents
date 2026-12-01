import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_906_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 202913604079687311403
    (prefixProducts 57541523965341613 [81018465710462545231, 202913604079687311403]) 6 = true := by
  decide +kernel

theorem far_prefix_first_numeric_907_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 222800780807521697791
    (prefixProducts 57541523965341613 [81018465710462545231, 222800780807521697791]) 37 = true := by
  decide +kernel

theorem far_prefix_first_numeric_908_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 314422407899058274303
    (prefixProducts 57541523965341613 [81018465710462545231, 314422407899058274303]) 23 = true := by
  decide +kernel

theorem far_prefix_first_numeric_909_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 342821937246779184127
    (prefixProducts 57541523965341613 [81018465710462545231, 342821937246779184127]) 14 = true := by
  decide +kernel

theorem far_prefix_first_numeric_910_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 111400390403704158943
    (prefixProducts 57541523965341613 [104485412229994807747, 111400390403704158943]) 7 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_906_361
#print axioms far_prefix_first_numeric_907_361
#print axioms far_prefix_first_numeric_908_361
#print axioms far_prefix_first_numeric_909_361
#print axioms far_prefix_first_numeric_910_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
