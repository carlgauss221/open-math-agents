import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00102_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 62331255119565671263 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00103_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00102_488
#print axioms near_prefix_1_numeric_00103_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
