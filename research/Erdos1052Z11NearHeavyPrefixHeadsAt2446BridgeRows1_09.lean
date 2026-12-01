import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_09_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 314422407899058274303).length ≤ 31 := by
  decide +kernel

theorem near_head_bridge_1_09_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 314422407899058274303 0 4 = true := by
  decide +kernel

theorem near_head_bridge_1_09_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 314422407899058274303 4 5 = true := by
  decide +kernel

theorem near_head_bridge_1_09_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 314422407899058274303 9 7 = true := by
  decide +kernel

theorem near_head_bridge_1_09_03 : nearHeadBridgeRange 57541523965341613 40509232342592651263 314422407899058274303 16 13 = true := by
  decide +kernel

theorem near_head_bridge_1_09_04 : nearHeadBridgeRange 57541523965341613 40509232342592651263 314422407899058274303 29 2 = true := by
  decide +kernel

theorem near_head_bridge_1_09_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 314422407899058274303 0 31 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 314422407899058274303 0 4 27 near_head_bridge_1_09_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 314422407899058274303 4 5 22 near_head_bridge_1_09_01
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 314422407899058274303 9 7 15 near_head_bridge_1_09_02
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 314422407899058274303 16 13 2 near_head_bridge_1_09_03
    near_head_bridge_1_09_04))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
