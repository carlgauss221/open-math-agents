import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2325_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 222800780807521697791]) 79 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2326_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 314422407899058274303]) 65 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2327_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 342821937246779184127]) 56 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2328_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 383634630657928331263]) 104 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2325_327
#print axioms far_prefix_first_numeric_2326_327
#print axioms far_prefix_first_numeric_2327_327
#print axioms far_prefix_first_numeric_2328_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
