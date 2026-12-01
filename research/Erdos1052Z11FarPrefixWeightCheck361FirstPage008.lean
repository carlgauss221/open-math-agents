import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_078_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 383634630657928331263]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_079_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 421232720687428272127]) 33 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_078_361
#print axioms far_prefix_first_numeric_079_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
