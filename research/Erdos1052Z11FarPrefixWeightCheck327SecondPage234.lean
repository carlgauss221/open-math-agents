import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1584_327 :
    farPrefixWeightCheck327 57541523968855453 7 2 104485412229994807747
    (prefixProducts 57541523968855453 [104485412229994807747]) 36 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1585_327 :
    farPrefixWeightCheck327 57541523968855453 7 2 117845041088275939327
    (prefixProducts 57541523968855453 [117845041088275939327]) 73 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1586_327 :
    farPrefixWeightCheck327 57541523968855453 7 2 177917354031751407391
    (prefixProducts 57541523968855453 [177917354031751407391]) 39 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1587_327 :
    farPrefixWeightCheck327 57541523968855453 7 2 202913604079687311403
    (prefixProducts 57541523968855453 [202913604079687311403]) 36 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1588_327 :
    farPrefixWeightCheck327 57541523968855453 7 2 222800780807521697791
    (prefixProducts 57541523968855453 [222800780807521697791]) 67 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1584_327
#print axioms far_prefix_second_numeric_1585_327
#print axioms far_prefix_second_numeric_1586_327
#print axioms far_prefix_second_numeric_1587_327
#print axioms far_prefix_second_numeric_1588_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
