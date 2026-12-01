import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_01_05 : nearHeadBridgeRange 57541523968855453 25364273089539473407 177917354031751407391 11 3 = true := by
  decide +kernel

theorem near_head_bridge_2_01_06 : nearHeadBridgeRange 57541523968855453 25364273089539473407 177917354031751407391 14 4 = true := by
  decide +kernel

theorem near_head_bridge_2_01_07 : nearHeadBridgeRange 57541523968855453 25364273089539473407 177917354031751407391 18 7 = true := by
  decide +kernel

theorem near_head_bridge_2_01_08 : nearHeadBridgeRange 57541523968855453 25364273089539473407 177917354031751407391 25 12 = true := by
  decide +kernel

theorem near_head_bridge_2_01_09 : nearHeadBridgeRange 57541523968855453 25364273089539473407 177917354031751407391 37 3 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
