import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_370_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 314422407899058274303]) 25 = true := by
  decide +kernel

theorem far_prefix_first_numeric_371_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 342821937246779184127]) 16 = true := by
  decide +kernel

theorem far_prefix_first_numeric_372_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 383634630657928331263]) 64 = true := by
  decide +kernel

theorem far_prefix_first_numeric_373_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 421232720687428272127]) 29 = true := by
  decide +kernel

theorem far_prefix_first_numeric_374_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 487300670404803166207]) 34 = true := by
  decide +kernel

theorem far_prefix_first_numeric_375_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 498650091216252698623]) 27 = true := by
  decide +kernel

theorem far_prefix_first_numeric_376_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 527497616439822516223]) 27 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_370_361
#print axioms far_prefix_first_numeric_371_361
#print axioms far_prefix_first_numeric_372_361
#print axioms far_prefix_first_numeric_373_361
#print axioms far_prefix_first_numeric_374_361
#print axioms far_prefix_first_numeric_375_361
#print axioms far_prefix_first_numeric_376_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
