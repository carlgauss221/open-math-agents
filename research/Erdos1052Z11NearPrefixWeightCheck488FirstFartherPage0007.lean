import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00037_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00038_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00039_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00040_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00037_488
#print axioms near_prefix_1_numeric_00038_488
#print axioms near_prefix_1_numeric_00039_488
#print axioms near_prefix_1_numeric_00040_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
