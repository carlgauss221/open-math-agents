import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_03_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 104485412229994807747).length ≤ 28 := by
  decide +kernel

theorem near_head_bridge_3_03_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 104485412229994807747 0 2 = true := by
  decide +kernel

theorem near_head_bridge_3_03_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 104485412229994807747 2 4 = true := by
  decide +kernel

theorem near_head_bridge_3_03_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 104485412229994807747 6 5 = true := by
  decide +kernel

theorem near_head_bridge_3_03_03 : nearHeadBridgeRange 57541523968855453 40509232342592651263 104485412229994807747 11 9 = true := by
  decide +kernel

theorem near_head_bridge_3_03_04 : nearHeadBridgeRange 57541523968855453 40509232342592651263 104485412229994807747 20 8 = true := by
  decide +kernel

theorem near_head_bridge_3_03_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 104485412229994807747 0 28 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 104485412229994807747 0 2 26 near_head_bridge_3_03_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 104485412229994807747 2 4 22 near_head_bridge_3_03_01
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 104485412229994807747 6 5 17 near_head_bridge_3_03_02
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 104485412229994807747 11 9 8 near_head_bridge_3_03_03
    near_head_bridge_3_03_04))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
