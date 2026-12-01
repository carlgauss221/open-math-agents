import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_02_05 : nearHeadBridgeRange 57541523968855453 25364273089539473407 222800780807521697791 10 3 = true := by
  decide +kernel

theorem near_head_bridge_2_02_06 : nearHeadBridgeRange 57541523968855453 25364273089539473407 222800780807521697791 13 4 = true := by
  decide +kernel

theorem near_head_bridge_2_02_07 : nearHeadBridgeRange 57541523968855453 25364273089539473407 222800780807521697791 17 7 = true := by
  decide +kernel

theorem near_head_bridge_2_02_08 : nearHeadBridgeRange 57541523968855453 25364273089539473407 222800780807521697791 24 13 = true := by
  decide +kernel

theorem near_head_bridge_2_02_09 : nearHeadBridgeRange 57541523968855453 25364273089539473407 222800780807521697791 37 1 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
