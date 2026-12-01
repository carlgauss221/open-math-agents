import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_991_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 117845041088275939327, 222800780807521697791]) 109 = true := by
  decide +kernel

theorem far_prefix_second_numeric_992_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 117845041088275939327, 314422407899058274303]) 95 = true := by
  decide +kernel

theorem far_prefix_second_numeric_993_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 117845041088275939327, 342821937246779184127]) 86 = true := by
  decide +kernel

theorem far_prefix_second_numeric_994_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 117845041088275939327, 383634630657928331263]) 134 = true := by
  decide +kernel

theorem far_prefix_second_numeric_995_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 117845041088275939327, 421232720687428272127]) 99 = true := by
  decide +kernel

theorem far_prefix_second_numeric_996_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 117845041088275939327, 487300670404803166207]) 104 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_991_327
#print axioms far_prefix_second_numeric_992_327
#print axioms far_prefix_second_numeric_993_327
#print axioms far_prefix_second_numeric_994_327
#print axioms far_prefix_second_numeric_995_327
#print axioms far_prefix_second_numeric_996_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
