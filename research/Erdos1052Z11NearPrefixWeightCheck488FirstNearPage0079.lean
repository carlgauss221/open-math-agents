import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00387_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 177917354031751407391 2450808588881491496767 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00388_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 177917354031751407391 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00389_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 177917354031751407391 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00390_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00387_488
#print axioms near_prefix_0_numeric_00388_488
#print axioms near_prefix_0_numeric_00389_488
#print axioms near_prefix_0_numeric_00390_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
