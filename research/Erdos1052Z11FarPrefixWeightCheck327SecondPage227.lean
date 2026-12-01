import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1533_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 222800780807521697791
    (prefixProducts 57541523968855453 [70243201813508792023, 104485412229994807747, 117845041088275939327, 222800780807521697791]) 111 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1534_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [70243201813508792023, 104485412229994807747, 117845041088275939327, 314422407899058274303]) 97 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1535_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [70243201813508792023, 104485412229994807747, 117845041088275939327, 342821937246779184127]) 88 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1533_327
#print axioms far_prefix_second_numeric_1534_327
#print axioms far_prefix_second_numeric_1535_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
