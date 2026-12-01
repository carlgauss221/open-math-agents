import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00769_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00770_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00771_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 1545350439897193424527 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00769_457
#print axioms near_prefix_0_numeric_00770_457
#print axioms near_prefix_0_numeric_00771_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
