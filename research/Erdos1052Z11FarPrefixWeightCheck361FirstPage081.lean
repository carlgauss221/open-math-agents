import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_517_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 342821937246779184127]) 52 = true := by
  decide +kernel

theorem far_prefix_first_numeric_518_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 383634630657928331263]) 100 = true := by
  decide +kernel

theorem far_prefix_first_numeric_519_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 421232720687428272127]) 65 = true := by
  decide +kernel

theorem far_prefix_first_numeric_520_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 487300670404803166207]) 70 = true := by
  decide +kernel

theorem far_prefix_first_numeric_521_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 498650091216252698623]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_522_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 177917354031751407391
    (prefixProducts 57541523965341613 [58922351164924629223, 177917354031751407391]) 8 = true := by
  decide +kernel

theorem far_prefix_first_numeric_523_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 202913604079687311403]) 5 = true := by
  decide +kernel

theorem far_prefix_first_numeric_524_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 222800780807521697791]) 36 = true := by
  decide +kernel

theorem far_prefix_first_numeric_525_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 314422407899058274303]) 22 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_517_361
#print axioms far_prefix_first_numeric_518_361
#print axioms far_prefix_first_numeric_519_361
#print axioms far_prefix_first_numeric_520_361
#print axioms far_prefix_first_numeric_521_361
#print axioms far_prefix_first_numeric_522_361
#print axioms far_prefix_first_numeric_523_361
#print axioms far_prefix_first_numeric_524_361
#print axioms far_prefix_first_numeric_525_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
