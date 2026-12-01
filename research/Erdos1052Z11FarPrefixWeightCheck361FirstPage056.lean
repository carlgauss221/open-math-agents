import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_400_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 111400390403704158943, 222800780807521697791]) 45 = true := by
  decide +kernel

theorem far_prefix_first_numeric_401_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 111400390403704158943, 314422407899058274303]) 31 = true := by
  decide +kernel

theorem far_prefix_first_numeric_402_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 111400390403704158943, 342821937246779184127]) 22 = true := by
  decide +kernel

theorem far_prefix_first_numeric_403_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 111400390403704158943, 383634630657928331263]) 70 = true := by
  decide +kernel

theorem far_prefix_first_numeric_404_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 111400390403704158943, 421232720687428272127]) 35 = true := by
  decide +kernel

theorem far_prefix_first_numeric_405_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 111400390403704158943, 487300670404803166207]) 40 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_400_361
#print axioms far_prefix_first_numeric_401_361
#print axioms far_prefix_first_numeric_402_361
#print axioms far_prefix_first_numeric_403_361
#print axioms far_prefix_first_numeric_404_361
#print axioms far_prefix_first_numeric_405_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
