import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00263_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00264_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 6586324892829310687651 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00265_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 8439961874473915773151 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00263_457
#print axioms near_prefix_2_numeric_00264_457
#print axioms near_prefix_2_numeric_00265_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
