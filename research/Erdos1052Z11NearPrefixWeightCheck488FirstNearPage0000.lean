import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00000_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 18505519322966204489971 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00001_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00002_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00000_488
#print axioms near_prefix_0_numeric_00001_488
#print axioms near_prefix_0_numeric_00002_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
