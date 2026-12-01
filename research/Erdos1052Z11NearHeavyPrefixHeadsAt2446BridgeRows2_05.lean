import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_05_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 383634630657928331263).length ≤ 31 := by
  decide +kernel

theorem near_head_bridge_2_05_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 383634630657928331263 0 2 = true := by
  decide +kernel

theorem near_head_bridge_2_05_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 383634630657928331263 2 3 = true := by
  decide +kernel

theorem near_head_bridge_2_05_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 383634630657928331263 5 4 = true := by
  decide +kernel

theorem near_head_bridge_2_05_03 : nearHeadBridgeRange 57541523968855453 25364273089539473407 383634630657928331263 9 5 = true := by
  decide +kernel

theorem near_head_bridge_2_05_04 : nearHeadBridgeRange 57541523968855453 25364273089539473407 383634630657928331263 14 9 = true := by
  decide +kernel

theorem near_head_bridge_2_05_05 : nearHeadBridgeRange 57541523968855453 25364273089539473407 383634630657928331263 23 8 = true := by
  decide +kernel

theorem near_head_bridge_2_05_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 383634630657928331263 0 31 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 383634630657928331263 0 2 29 near_head_bridge_2_05_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 383634630657928331263 2 3 26 near_head_bridge_2_05_01
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 383634630657928331263 5 4 22 near_head_bridge_2_05_02
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 383634630657928331263 9 5 17 near_head_bridge_2_05_03
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 383634630657928331263 14 9 8 near_head_bridge_2_05_04
    near_head_bridge_2_05_05)))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
