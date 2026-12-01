import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1509_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 111400390403704158943, 202913604079687311403]) 46 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1510_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 111400390403704158943, 222800780807521697791]) 77 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1511_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 104485412229994807747, 111400390403704158943, 314422407899058274303]) 63 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1509_327
#print axioms far_prefix_first_numeric_1510_327
#print axioms far_prefix_first_numeric_1511_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
