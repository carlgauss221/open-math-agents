import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00523_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 202913604079687311403 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00524_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00525_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 314422407899058274303 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00526_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00523_457
#print axioms near_prefix_1_numeric_00524_457
#print axioms near_prefix_1_numeric_00525_457
#print axioms near_prefix_1_numeric_00526_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
