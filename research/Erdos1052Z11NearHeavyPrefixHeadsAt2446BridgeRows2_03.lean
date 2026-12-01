import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_03_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 314422407899058274303).length ≤ 31 := by
  decide +kernel

theorem near_head_bridge_2_03_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 314422407899058274303 0 2 = true := by
  decide +kernel

theorem near_head_bridge_2_03_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 314422407899058274303 2 3 = true := by
  decide +kernel

theorem near_head_bridge_2_03_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 314422407899058274303 5 4 = true := by
  decide +kernel

theorem near_head_bridge_2_03_03 : nearHeadBridgeRange 57541523968855453 25364273089539473407 314422407899058274303 9 5 = true := by
  decide +kernel

theorem near_head_bridge_2_03_04 : nearHeadBridgeRange 57541523968855453 25364273089539473407 314422407899058274303 14 8 = true := by
  decide +kernel

theorem near_head_bridge_2_03_05 : nearHeadBridgeRange 57541523968855453 25364273089539473407 314422407899058274303 22 9 = true := by
  decide +kernel

theorem near_head_bridge_2_03_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 314422407899058274303 0 31 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 314422407899058274303 0 2 29 near_head_bridge_2_03_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 314422407899058274303 2 3 26 near_head_bridge_2_03_01
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 314422407899058274303 5 4 22 near_head_bridge_2_03_02
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 314422407899058274303 9 5 17 near_head_bridge_2_03_03
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 314422407899058274303 14 8 9 near_head_bridge_2_03_04
    near_head_bridge_2_03_05)))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
