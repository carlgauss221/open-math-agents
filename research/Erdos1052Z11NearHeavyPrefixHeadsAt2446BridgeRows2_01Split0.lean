import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_01_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 177917354031751407391).length ≤ 40 := by
  decide +kernel

theorem near_head_bridge_2_01_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 177917354031751407391 0 2 = true := by
  decide +kernel

theorem near_head_bridge_2_01_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 177917354031751407391 2 2 = true := by
  decide +kernel

theorem near_head_bridge_2_01_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 177917354031751407391 4 2 = true := by
  decide +kernel

theorem near_head_bridge_2_01_03 : nearHeadBridgeRange 57541523968855453 25364273089539473407 177917354031751407391 6 2 = true := by
  decide +kernel

theorem near_head_bridge_2_01_04 : nearHeadBridgeRange 57541523968855453 25364273089539473407 177917354031751407391 8 3 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
