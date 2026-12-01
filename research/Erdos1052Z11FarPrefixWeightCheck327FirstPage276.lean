import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2040_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 177917354031751407391, 222800780807521697791]) 80 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2041_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 177917354031751407391, 314422407899058274303]) 66 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2040_327
#print axioms far_prefix_first_numeric_2041_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
