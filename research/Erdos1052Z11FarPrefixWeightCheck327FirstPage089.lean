import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_639_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 314422407899058274303, 383634630657928331263]) 152 = true := by
  decide +kernel

theorem far_prefix_first_numeric_640_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 314422407899058274303, 421232720687428272127]) 117 = true := by
  decide +kernel

theorem far_prefix_first_numeric_641_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 314422407899058274303, 487300670404803166207]) 122 = true := by
  decide +kernel

theorem far_prefix_first_numeric_642_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 314422407899058274303, 498650091216252698623]) 115 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_639_327
#print axioms far_prefix_first_numeric_640_327
#print axioms far_prefix_first_numeric_641_327
#print axioms far_prefix_first_numeric_642_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
