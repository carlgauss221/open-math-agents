import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_02_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 81018465710462545231).length ≤ 38 := by
  decide +kernel

theorem near_head_bridge_1_02_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 81018465710462545231 0 2 = true := by
  decide +kernel

theorem near_head_bridge_1_02_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 81018465710462545231 2 1 = true := by
  decide +kernel

theorem near_head_bridge_1_02_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 81018465710462545231 3 2 = true := by
  decide +kernel

theorem near_head_bridge_1_02_03 : nearHeadBridgeRange 57541523965341613 40509232342592651263 81018465710462545231 5 2 = true := by
  decide +kernel

theorem near_head_bridge_1_02_04 : nearHeadBridgeRange 57541523965341613 40509232342592651263 81018465710462545231 7 3 = true := by
  decide +kernel

theorem near_head_bridge_1_02_05 : nearHeadBridgeRange 57541523965341613 40509232342592651263 81018465710462545231 10 4 = true := by
  decide +kernel

theorem near_head_bridge_1_02_06 : nearHeadBridgeRange 57541523965341613 40509232342592651263 81018465710462545231 14 6 = true := by
  decide +kernel

theorem near_head_bridge_1_02_07 : nearHeadBridgeRange 57541523965341613 40509232342592651263 81018465710462545231 20 10 = true := by
  decide +kernel

theorem near_head_bridge_1_02_08 : nearHeadBridgeRange 57541523965341613 40509232342592651263 81018465710462545231 30 8 = true := by
  decide +kernel

theorem near_head_bridge_1_02_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 81018465710462545231 0 38 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 81018465710462545231 0 2 36 near_head_bridge_1_02_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 81018465710462545231 2 1 35 near_head_bridge_1_02_01
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 81018465710462545231 3 2 33 near_head_bridge_1_02_02
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 81018465710462545231 5 2 31 near_head_bridge_1_02_03
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 81018465710462545231 7 3 28 near_head_bridge_1_02_04
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 81018465710462545231 10 4 24 near_head_bridge_1_02_05
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 81018465710462545231 14 6 18 near_head_bridge_1_02_06
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 81018465710462545231 20 10 8 near_head_bridge_1_02_07
    near_head_bridge_1_02_08))))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
