import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_05_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 177917354031751407391).length ≤ 35 := by
  decide +kernel

theorem near_head_bridge_3_05_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 177917354031751407391 0 3 = true := by
  decide +kernel

theorem near_head_bridge_3_05_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 177917354031751407391 3 3 = true := by
  decide +kernel

theorem near_head_bridge_3_05_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 177917354031751407391 6 5 = true := by
  decide +kernel

theorem near_head_bridge_3_05_03 : nearHeadBridgeRange 57541523968855453 40509232342592651263 177917354031751407391 11 7 = true := by
  decide +kernel

theorem near_head_bridge_3_05_04 : nearHeadBridgeRange 57541523968855453 40509232342592651263 177917354031751407391 18 12 = true := by
  decide +kernel

theorem near_head_bridge_3_05_05 : nearHeadBridgeRange 57541523968855453 40509232342592651263 177917354031751407391 30 5 = true := by
  decide +kernel

theorem near_head_bridge_3_05_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 177917354031751407391 0 35 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 177917354031751407391 0 3 32 near_head_bridge_3_05_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 177917354031751407391 3 3 29 near_head_bridge_3_05_01
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 177917354031751407391 6 5 24 near_head_bridge_3_05_02
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 177917354031751407391 11 7 17 near_head_bridge_3_05_03
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 177917354031751407391 18 12 5 near_head_bridge_3_05_04
    near_head_bridge_3_05_05)))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
