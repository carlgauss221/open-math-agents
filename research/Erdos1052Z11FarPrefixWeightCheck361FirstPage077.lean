import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_509_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 383634630657928331263]) 66 = true := by
  decide +kernel

theorem far_prefix_first_numeric_510_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 421232720687428272127]) 31 = true := by
  decide +kernel

theorem far_prefix_first_numeric_511_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 487300670404803166207]) 36 = true := by
  decide +kernel

theorem far_prefix_first_numeric_512_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 498650091216252698623]) 29 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_509_361
#print axioms far_prefix_first_numeric_510_361
#print axioms far_prefix_first_numeric_511_361
#print axioms far_prefix_first_numeric_512_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
