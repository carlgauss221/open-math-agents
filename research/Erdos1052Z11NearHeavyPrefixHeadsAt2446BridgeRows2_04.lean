import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_04_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 342821937246779184127).length ≤ 28 := by
  decide +kernel

theorem near_head_bridge_2_04_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 342821937246779184127 0 2 = true := by
  decide +kernel

theorem near_head_bridge_2_04_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 342821937246779184127 2 3 = true := by
  decide +kernel

theorem near_head_bridge_2_04_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 342821937246779184127 5 4 = true := by
  decide +kernel

theorem near_head_bridge_2_04_03 : nearHeadBridgeRange 57541523968855453 25364273089539473407 342821937246779184127 9 6 = true := by
  decide +kernel

theorem near_head_bridge_2_04_04 : nearHeadBridgeRange 57541523968855453 25364273089539473407 342821937246779184127 15 13 = true := by
  decide +kernel

theorem near_head_bridge_2_04_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 342821937246779184127 0 28 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 342821937246779184127 0 2 26 near_head_bridge_2_04_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 342821937246779184127 2 3 23 near_head_bridge_2_04_01
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 342821937246779184127 5 4 19 near_head_bridge_2_04_02
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 342821937246779184127 9 6 13 near_head_bridge_2_04_03
    near_head_bridge_2_04_04))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
