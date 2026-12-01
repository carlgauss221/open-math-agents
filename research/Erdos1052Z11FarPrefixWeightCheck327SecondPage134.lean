import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_927_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 222800780807521697791]) 74 = true := by
  decide +kernel

theorem far_prefix_second_numeric_928_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 314422407899058274303]) 60 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_927_327
#print axioms far_prefix_second_numeric_928_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
