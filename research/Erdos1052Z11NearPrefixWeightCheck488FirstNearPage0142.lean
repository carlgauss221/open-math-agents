import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00692_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00693_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 1994594657339799240703 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00694_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 222800780807521697791 2190080839788595206463 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00692_488
#print axioms near_prefix_0_numeric_00693_488
#print axioms near_prefix_0_numeric_00694_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
