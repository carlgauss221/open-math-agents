import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_07_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 222800780807521697791).length ≤ 33 := by
  decide +kernel

theorem near_head_bridge_3_07_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 222800780807521697791 0 3 = true := by
  decide +kernel

theorem near_head_bridge_3_07_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 222800780807521697791 3 4 = true := by
  decide +kernel

theorem near_head_bridge_3_07_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 222800780807521697791 7 6 = true := by
  decide +kernel

theorem near_head_bridge_3_07_03 : nearHeadBridgeRange 57541523968855453 40509232342592651263 222800780807521697791 13 9 = true := by
  decide +kernel

theorem near_head_bridge_3_07_04 : nearHeadBridgeRange 57541523968855453 40509232342592651263 222800780807521697791 22 11 = true := by
  decide +kernel

theorem near_head_bridge_3_07_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 222800780807521697791 0 33 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 222800780807521697791 0 3 30 near_head_bridge_3_07_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 222800780807521697791 3 4 26 near_head_bridge_3_07_01
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 222800780807521697791 7 6 20 near_head_bridge_3_07_02
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 222800780807521697791 13 9 11 near_head_bridge_3_07_03
    near_head_bridge_3_07_04))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
