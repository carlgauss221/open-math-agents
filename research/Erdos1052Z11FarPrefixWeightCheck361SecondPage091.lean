import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_582_361 :
    farPrefixWeightCheck361 57541523968855453 7 2 104485412229994807747
    (prefixProducts 57541523968855453 [104485412229994807747]) 2 = true := by
  decide +kernel

theorem far_prefix_second_numeric_583_361 :
    farPrefixWeightCheck361 57541523968855453 7 2 117845041088275939327
    (prefixProducts 57541523968855453 [117845041088275939327]) 39 = true := by
  decide +kernel

theorem far_prefix_second_numeric_584_361 :
    farPrefixWeightCheck361 57541523968855453 7 2 177917354031751407391
    (prefixProducts 57541523968855453 [177917354031751407391]) 5 = true := by
  decide +kernel

theorem far_prefix_second_numeric_585_361 :
    farPrefixWeightCheck361 57541523968855453 7 2 202913604079687311403
    (prefixProducts 57541523968855453 [202913604079687311403]) 2 = true := by
  decide +kernel

theorem far_prefix_second_numeric_586_361 :
    farPrefixWeightCheck361 57541523968855453 7 2 222800780807521697791
    (prefixProducts 57541523968855453 [222800780807521697791]) 33 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_582_361
#print axioms far_prefix_second_numeric_583_361
#print axioms far_prefix_second_numeric_584_361
#print axioms far_prefix_second_numeric_585_361
#print axioms far_prefix_second_numeric_586_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
