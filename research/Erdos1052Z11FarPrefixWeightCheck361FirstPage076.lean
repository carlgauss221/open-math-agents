import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_505_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 202913604079687311403]) 10 = true := by
  decide +kernel

theorem far_prefix_first_numeric_506_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 222800780807521697791]) 41 = true := by
  decide +kernel

theorem far_prefix_first_numeric_507_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 314422407899058274303]) 27 = true := by
  decide +kernel

theorem far_prefix_first_numeric_508_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 342821937246779184127]) 18 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_505_361
#print axioms far_prefix_first_numeric_506_361
#print axioms far_prefix_first_numeric_507_361
#print axioms far_prefix_first_numeric_508_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
