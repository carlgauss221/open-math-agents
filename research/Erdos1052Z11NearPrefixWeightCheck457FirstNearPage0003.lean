import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00003_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00004_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 39212932150208625594367 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00005_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 45546842034530097485311 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00003_457
#print axioms near_prefix_0_numeric_00004_457
#print axioms near_prefix_0_numeric_00005_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
