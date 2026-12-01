import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_07_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 202913604079687311403).length ≤ 29 := by
  decide +kernel

theorem near_head_bridge_1_07_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 202913604079687311403 0 3 = true := by
  decide +kernel

theorem near_head_bridge_1_07_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 202913604079687311403 3 5 = true := by
  decide +kernel

theorem near_head_bridge_1_07_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 202913604079687311403 8 7 = true := by
  decide +kernel

theorem near_head_bridge_1_07_03 : nearHeadBridgeRange 57541523965341613 40509232342592651263 202913604079687311403 15 14 = true := by
  decide +kernel

theorem near_head_bridge_1_07_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 202913604079687311403 0 29 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 202913604079687311403 0 3 26 near_head_bridge_1_07_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 202913604079687311403 3 5 21 near_head_bridge_1_07_01
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 202913604079687311403 8 7 14 near_head_bridge_1_07_02
    near_head_bridge_1_07_03)))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
