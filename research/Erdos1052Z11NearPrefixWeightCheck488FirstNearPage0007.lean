import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00030_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 111400390403704158943 9803234355530954362111 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00031_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 111400390403704158943 10884592478940280645777 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00032_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 111400390403704158943 10953302443211727306751 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00033_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 111400390403704158943 17383762203182467708417 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00030_488
#print axioms near_prefix_0_numeric_00031_488
#print axioms near_prefix_0_numeric_00032_488
#print axioms near_prefix_0_numeric_00033_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
