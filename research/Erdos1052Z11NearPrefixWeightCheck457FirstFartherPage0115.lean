import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00625_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00626_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00627_457 : nearPrefixHeadCheck457 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 4380161736887551497871 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00628_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 314422407899058274303 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00625_457
#print axioms near_prefix_1_numeric_00626_457
#print axioms near_prefix_1_numeric_00627_457
#print axioms near_prefix_1_numeric_00628_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
