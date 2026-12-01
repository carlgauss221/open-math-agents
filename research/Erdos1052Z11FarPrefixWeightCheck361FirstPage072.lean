import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_484_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 222800780807521697791]) 38 = true := by
  decide +kernel

theorem far_prefix_first_numeric_485_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 314422407899058274303]) 24 = true := by
  decide +kernel

theorem far_prefix_first_numeric_486_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 342821937246779184127]) 15 = true := by
  decide +kernel

theorem far_prefix_first_numeric_487_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 383634630657928331263]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_488_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 421232720687428272127]) 28 = true := by
  decide +kernel

theorem far_prefix_first_numeric_489_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 487300670404803166207]) 33 = true := by
  decide +kernel

theorem far_prefix_first_numeric_490_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 498650091216252698623]) 26 = true := by
  decide +kernel

theorem far_prefix_first_numeric_491_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 527497616439822516223]) 26 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_484_361
#print axioms far_prefix_first_numeric_485_361
#print axioms far_prefix_first_numeric_486_361
#print axioms far_prefix_first_numeric_487_361
#print axioms far_prefix_first_numeric_488_361
#print axioms far_prefix_first_numeric_489_361
#print axioms far_prefix_first_numeric_490_361
#print axioms far_prefix_first_numeric_491_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
