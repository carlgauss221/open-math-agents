import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2363_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 942757631008264484863
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 117845041088275939327, 222800780807521697791, 942757631008264484863]) 124 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2364_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 117845041088275939327, 314422407899058274303]) 99 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2365_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 117845041088275939327, 342821937246779184127]) 90 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2363_327
#print axioms far_prefix_first_numeric_2364_327
#print axioms far_prefix_first_numeric_2365_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
