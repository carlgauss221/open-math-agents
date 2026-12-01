import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_10_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 342821937246779184127).length ≤ 29 := by
  decide +kernel

theorem near_head_bridge_1_10_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 342821937246779184127 0 4 = true := by
  decide +kernel

theorem near_head_bridge_1_10_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 342821937246779184127 4 5 = true := by
  decide +kernel

theorem near_head_bridge_1_10_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 342821937246779184127 9 8 = true := by
  decide +kernel

theorem near_head_bridge_1_10_03 : nearHeadBridgeRange 57541523965341613 40509232342592651263 342821937246779184127 17 12 = true := by
  decide +kernel

theorem near_head_bridge_1_10_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 342821937246779184127 0 29 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 342821937246779184127 0 4 25 near_head_bridge_1_10_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 342821937246779184127 4 5 20 near_head_bridge_1_10_01
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 342821937246779184127 9 8 12 near_head_bridge_1_10_02
    near_head_bridge_1_10_03)))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
