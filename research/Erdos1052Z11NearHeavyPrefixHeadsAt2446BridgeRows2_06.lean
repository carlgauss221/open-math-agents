import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_06_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 421232720687428272127).length ≤ 29 := by
  decide +kernel

theorem near_head_bridge_2_06_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 421232720687428272127 0 3 = true := by
  decide +kernel

theorem near_head_bridge_2_06_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 421232720687428272127 3 4 = true := by
  decide +kernel

theorem near_head_bridge_2_06_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 421232720687428272127 7 5 = true := by
  decide +kernel

theorem near_head_bridge_2_06_03 : nearHeadBridgeRange 57541523968855453 25364273089539473407 421232720687428272127 12 9 = true := by
  decide +kernel

theorem near_head_bridge_2_06_04 : nearHeadBridgeRange 57541523968855453 25364273089539473407 421232720687428272127 21 8 = true := by
  decide +kernel

theorem near_head_bridge_2_06_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 421232720687428272127 0 29 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 421232720687428272127 0 3 26 near_head_bridge_2_06_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 421232720687428272127 3 4 22 near_head_bridge_2_06_01
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 421232720687428272127 7 5 17 near_head_bridge_2_06_02
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 421232720687428272127 12 9 8 near_head_bridge_2_06_03
    near_head_bridge_2_06_04))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
