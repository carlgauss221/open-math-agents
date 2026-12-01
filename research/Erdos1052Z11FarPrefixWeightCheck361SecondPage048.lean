import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_336_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 117845041088275939327, 222800780807521697791]) 77 = true := by
  decide +kernel

theorem far_prefix_second_numeric_337_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 117845041088275939327, 314422407899058274303]) 63 = true := by
  decide +kernel

theorem far_prefix_second_numeric_338_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 117845041088275939327, 342821937246779184127]) 54 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_336_361
#print axioms far_prefix_second_numeric_337_361
#print axioms far_prefix_second_numeric_338_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
