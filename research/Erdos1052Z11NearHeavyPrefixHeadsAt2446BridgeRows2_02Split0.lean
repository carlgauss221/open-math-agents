import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_02_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 222800780807521697791).length ≤ 38 := by
  decide +kernel

theorem near_head_bridge_2_02_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 222800780807521697791 0 2 = true := by
  decide +kernel

theorem near_head_bridge_2_02_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 222800780807521697791 2 1 = true := by
  decide +kernel

theorem near_head_bridge_2_02_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 222800780807521697791 3 2 = true := by
  decide +kernel

theorem near_head_bridge_2_02_03 : nearHeadBridgeRange 57541523968855453 25364273089539473407 222800780807521697791 5 2 = true := by
  decide +kernel

theorem near_head_bridge_2_02_04 : nearHeadBridgeRange 57541523968855453 25364273089539473407 222800780807521697791 7 3 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
