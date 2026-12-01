import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00151_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00152_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00153_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00154_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00151_488
#print axioms near_prefix_0_numeric_00152_488
#print axioms near_prefix_0_numeric_00153_488
#print axioms near_prefix_0_numeric_00154_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
