import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00190_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 52312028114205820387327 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00191_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 60336654983836014215167 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00192_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00193_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 8439961874473915773151 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00190_457
#print axioms near_prefix_2_numeric_00191_457
#print axioms near_prefix_2_numeric_00192_457
#print axioms near_prefix_2_numeric_00193_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
