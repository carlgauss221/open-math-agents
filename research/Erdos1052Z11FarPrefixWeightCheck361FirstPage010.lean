import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_094_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 1684930904856882839551
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 1684930904856882839551]) 39 = true := by
  decide +kernel

theorem far_prefix_first_numeric_095_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 1729323243444820508671
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 1729323243444820508671]) 28 = true := by
  decide +kernel

theorem far_prefix_first_numeric_096_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 177917354031751407391]) 18 = true := by
  decide +kernel

theorem far_prefix_first_numeric_097_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 202913604079687311403]) 15 = true := by
  decide +kernel

theorem far_prefix_first_numeric_098_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 222800780807521697791]) 46 = true := by
  decide +kernel

theorem far_prefix_first_numeric_099_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 314422407899058274303]) 32 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_094_361
#print axioms far_prefix_first_numeric_095_361
#print axioms far_prefix_first_numeric_096_361
#print axioms far_prefix_first_numeric_097_361
#print axioms far_prefix_first_numeric_098_361
#print axioms far_prefix_first_numeric_099_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
