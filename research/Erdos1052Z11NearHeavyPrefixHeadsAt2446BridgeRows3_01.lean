import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_01_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 70243201813508792023).length ≤ 39 := by
  decide +kernel

theorem near_head_bridge_3_01_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 70243201813508792023 0 2 = true := by
  decide +kernel

theorem near_head_bridge_3_01_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 70243201813508792023 2 2 = true := by
  decide +kernel

theorem near_head_bridge_3_01_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 70243201813508792023 4 2 = true := by
  decide +kernel

theorem near_head_bridge_3_01_03 : nearHeadBridgeRange 57541523968855453 40509232342592651263 70243201813508792023 6 3 = true := by
  decide +kernel

theorem near_head_bridge_3_01_04 : nearHeadBridgeRange 57541523968855453 40509232342592651263 70243201813508792023 9 4 = true := by
  decide +kernel

theorem near_head_bridge_3_01_05 : nearHeadBridgeRange 57541523968855453 40509232342592651263 70243201813508792023 13 5 = true := by
  decide +kernel

theorem near_head_bridge_3_01_06 : nearHeadBridgeRange 57541523968855453 40509232342592651263 70243201813508792023 18 9 = true := by
  decide +kernel

theorem near_head_bridge_3_01_07 : nearHeadBridgeRange 57541523968855453 40509232342592651263 70243201813508792023 27 12 = true := by
  decide +kernel

theorem near_head_bridge_3_01_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 70243201813508792023 0 39 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 70243201813508792023 0 2 37 near_head_bridge_3_01_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 70243201813508792023 2 2 35 near_head_bridge_3_01_01
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 70243201813508792023 4 2 33 near_head_bridge_3_01_02
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 70243201813508792023 6 3 30 near_head_bridge_3_01_03
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 70243201813508792023 9 4 26 near_head_bridge_3_01_04
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 70243201813508792023 13 5 21 near_head_bridge_3_01_05
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 70243201813508792023 18 9 12 near_head_bridge_3_01_06
    near_head_bridge_3_01_07)))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
