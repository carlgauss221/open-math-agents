import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_119_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 5185181805469602894847
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 222800780807521697791, 5185181805469602894847]) 87 = true := by
  decide +kernel

theorem far_prefix_first_numeric_120_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 314422407899058274303]) 63 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_119_327
#print axioms far_prefix_first_numeric_120_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
