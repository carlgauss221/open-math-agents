import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_02_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 81018465710462545231).length ≤ 35 := by
  decide +kernel

theorem near_head_bridge_3_02_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 81018465710462545231 0 2 = true := by
  decide +kernel

theorem near_head_bridge_3_02_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 81018465710462545231 2 2 = true := by
  decide +kernel

theorem near_head_bridge_3_02_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 81018465710462545231 4 3 = true := by
  decide +kernel

theorem near_head_bridge_3_02_03 : nearHeadBridgeRange 57541523968855453 40509232342592651263 81018465710462545231 7 4 = true := by
  decide +kernel

theorem near_head_bridge_3_02_04 : nearHeadBridgeRange 57541523968855453 40509232342592651263 81018465710462545231 11 6 = true := by
  decide +kernel

theorem near_head_bridge_3_02_05 : nearHeadBridgeRange 57541523968855453 40509232342592651263 81018465710462545231 17 10 = true := by
  decide +kernel

theorem near_head_bridge_3_02_06 : nearHeadBridgeRange 57541523968855453 40509232342592651263 81018465710462545231 27 8 = true := by
  decide +kernel

theorem near_head_bridge_3_02_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 81018465710462545231 0 35 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 81018465710462545231 0 2 33 near_head_bridge_3_02_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 81018465710462545231 2 2 31 near_head_bridge_3_02_01
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 81018465710462545231 4 3 28 near_head_bridge_3_02_02
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 81018465710462545231 7 4 24 near_head_bridge_3_02_03
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 81018465710462545231 11 6 18 near_head_bridge_3_02_04
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 81018465710462545231 17 10 8 near_head_bridge_3_02_05
    near_head_bridge_3_02_06))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
