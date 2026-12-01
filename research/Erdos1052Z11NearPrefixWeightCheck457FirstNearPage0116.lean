import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00660_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00661_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 842465452428012702013 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00660_457
#print axioms near_prefix_0_numeric_00661_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
