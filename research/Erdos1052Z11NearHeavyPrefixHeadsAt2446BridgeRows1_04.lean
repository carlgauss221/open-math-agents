import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_04_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 111400390403704158943).length ≤ 35 := by
  decide +kernel

theorem near_head_bridge_1_04_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 111400390403704158943 0 1 = true := by
  decide +kernel

theorem near_head_bridge_1_04_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 111400390403704158943 1 2 = true := by
  decide +kernel

theorem near_head_bridge_1_04_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 111400390403704158943 3 2 = true := by
  decide +kernel

theorem near_head_bridge_1_04_03 : nearHeadBridgeRange 57541523965341613 40509232342592651263 111400390403704158943 5 3 = true := by
  decide +kernel

theorem near_head_bridge_1_04_04 : nearHeadBridgeRange 57541523965341613 40509232342592651263 111400390403704158943 8 4 = true := by
  decide +kernel

theorem near_head_bridge_1_04_05 : nearHeadBridgeRange 57541523965341613 40509232342592651263 111400390403704158943 12 6 = true := by
  decide +kernel

theorem near_head_bridge_1_04_06 : nearHeadBridgeRange 57541523965341613 40509232342592651263 111400390403704158943 18 11 = true := by
  decide +kernel

theorem near_head_bridge_1_04_07 : nearHeadBridgeRange 57541523965341613 40509232342592651263 111400390403704158943 29 6 = true := by
  decide +kernel

theorem near_head_bridge_1_04_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 111400390403704158943 0 35 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 111400390403704158943 0 1 34 near_head_bridge_1_04_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 111400390403704158943 1 2 32 near_head_bridge_1_04_01
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 111400390403704158943 3 2 30 near_head_bridge_1_04_02
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 111400390403704158943 5 3 27 near_head_bridge_1_04_03
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 111400390403704158943 8 4 23 near_head_bridge_1_04_04
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 111400390403704158943 12 6 17 near_head_bridge_1_04_05
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 111400390403704158943 18 11 6 near_head_bridge_1_04_06
    near_head_bridge_1_04_07)))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
