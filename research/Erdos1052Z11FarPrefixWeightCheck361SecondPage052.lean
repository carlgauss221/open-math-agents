import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_355_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 117845041088275939327, 202913604079687311403]) 44 = true := by
  decide +kernel

theorem far_prefix_second_numeric_356_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 117845041088275939327, 222800780807521697791]) 75 = true := by
  decide +kernel

theorem far_prefix_second_numeric_357_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 117845041088275939327, 314422407899058274303]) 61 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_355_361
#print axioms far_prefix_second_numeric_356_361
#print axioms far_prefix_second_numeric_357_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
