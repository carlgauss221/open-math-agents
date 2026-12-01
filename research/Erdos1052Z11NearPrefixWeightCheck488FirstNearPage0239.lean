import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01173_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 574669824898593973831 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01174_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 574669824898593973831 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01175_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 574669824898593973831 1545350439897193424527 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01176_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 648147725985517666303 842465452428012702013 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01173_488
#print axioms near_prefix_0_numeric_01174_488
#print axioms near_prefix_0_numeric_01175_488
#print axioms near_prefix_0_numeric_01176_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
