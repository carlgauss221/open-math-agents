import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2301_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 117845041088275939327, 222800780807521697791]) 118 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2302_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 117845041088275939327, 314422407899058274303]) 104 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2303_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 117845041088275939327, 342821937246779184127]) 95 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2301_327
#print axioms far_prefix_first_numeric_2302_327
#print axioms far_prefix_first_numeric_2303_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
