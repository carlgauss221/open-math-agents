import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_02249_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 574669824898593973831 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_0_numeric_02250_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 574669824898593973831 842465452428012702013 = true := by
  decide +kernel

theorem near_prefix_0_numeric_02251_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 574669824898593973831 921302829984080986111 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_02249_457
#print axioms near_prefix_0_numeric_02250_457
#print axioms near_prefix_0_numeric_02251_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
