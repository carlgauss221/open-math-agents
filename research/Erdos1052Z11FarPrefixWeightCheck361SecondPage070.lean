import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_469_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 222800780807521697791
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 222800780807521697791]) 81 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_469_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
