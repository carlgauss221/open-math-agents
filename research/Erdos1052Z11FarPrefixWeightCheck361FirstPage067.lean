import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_457_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 117845041088275939327
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 111400390403704158943, 117845041088275939327]) 49 = true := by
  decide +kernel

theorem far_prefix_first_numeric_458_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 111400390403704158943, 177917354031751407391]) 15 = true := by
  decide +kernel

theorem far_prefix_first_numeric_459_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 111400390403704158943, 202913604079687311403]) 12 = true := by
  decide +kernel

theorem far_prefix_first_numeric_460_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 111400390403704158943, 222800780807521697791]) 43 = true := by
  decide +kernel

theorem far_prefix_first_numeric_461_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 111400390403704158943, 314422407899058274303]) 29 = true := by
  decide +kernel

theorem far_prefix_first_numeric_462_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 111400390403704158943, 342821937246779184127]) 20 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_457_361
#print axioms far_prefix_first_numeric_458_361
#print axioms far_prefix_first_numeric_459_361
#print axioms far_prefix_first_numeric_460_361
#print axioms far_prefix_first_numeric_461_361
#print axioms far_prefix_first_numeric_462_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
