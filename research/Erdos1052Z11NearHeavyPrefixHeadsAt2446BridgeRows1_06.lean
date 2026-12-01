import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_06_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 177917354031751407391).length ≤ 37 := by
  decide +kernel

theorem near_head_bridge_1_06_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 177917354031751407391 0 2 = true := by
  decide +kernel

theorem near_head_bridge_1_06_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 177917354031751407391 2 3 = true := by
  decide +kernel

theorem near_head_bridge_1_06_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 177917354031751407391 5 4 = true := by
  decide +kernel

theorem near_head_bridge_1_06_03 : nearHeadBridgeRange 57541523965341613 40509232342592651263 177917354031751407391 9 5 = true := by
  decide +kernel

theorem near_head_bridge_1_06_04 : nearHeadBridgeRange 57541523965341613 40509232342592651263 177917354031751407391 14 7 = true := by
  decide +kernel

theorem near_head_bridge_1_06_05 : nearHeadBridgeRange 57541523965341613 40509232342592651263 177917354031751407391 21 13 = true := by
  decide +kernel

theorem near_head_bridge_1_06_06 : nearHeadBridgeRange 57541523965341613 40509232342592651263 177917354031751407391 34 3 = true := by
  decide +kernel

theorem near_head_bridge_1_06_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 177917354031751407391 0 37 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 177917354031751407391 0 2 35 near_head_bridge_1_06_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 177917354031751407391 2 3 32 near_head_bridge_1_06_01
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 177917354031751407391 5 4 28 near_head_bridge_1_06_02
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 177917354031751407391 9 5 23 near_head_bridge_1_06_03
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 177917354031751407391 14 7 16 near_head_bridge_1_06_04
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 177917354031751407391 21 13 3 near_head_bridge_1_06_05
    near_head_bridge_1_06_06))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
