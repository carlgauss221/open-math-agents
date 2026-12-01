import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01122_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01123_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1684930904856882839551 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01124_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1994594657339799240703 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01125_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2190080839788595206463 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01122_457
#print axioms near_prefix_2_numeric_01123_457
#print axioms near_prefix_2_numeric_01124_457
#print axioms near_prefix_2_numeric_01125_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
