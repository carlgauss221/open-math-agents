import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_562_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 117845041088275939327
    (prefixProducts 57541523968855453 [70243201813508792023, 117845041088275939327]) 42 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_562_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
