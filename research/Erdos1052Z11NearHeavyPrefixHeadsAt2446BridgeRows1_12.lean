import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_13_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 498650091216252698623).length ≤ 24 := by
  decide +kernel

theorem near_head_bridge_1_13_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 498650091216252698623 0 5 = true := by
  decide +kernel

theorem near_head_bridge_1_13_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 498650091216252698623 5 7 = true := by
  decide +kernel

theorem near_head_bridge_1_13_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 498650091216252698623 12 12 = true := by
  decide +kernel

theorem near_head_bridge_1_13_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 498650091216252698623 0 24 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 498650091216252698623 0 5 19 near_head_bridge_1_13_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 498650091216252698623 5 7 12 near_head_bridge_1_13_01
    near_head_bridge_1_13_02))

theorem near_head_bridge_1_14_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 527497616439822516223).length ≤ 25 := by
  decide +kernel

theorem near_head_bridge_1_14_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 527497616439822516223 0 5 = true := by
  decide +kernel

theorem near_head_bridge_1_14_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 527497616439822516223 5 7 = true := by
  decide +kernel

theorem near_head_bridge_1_14_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 527497616439822516223 12 13 = true := by
  decide +kernel

theorem near_head_bridge_1_14_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 527497616439822516223 0 25 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 527497616439822516223 0 5 20 near_head_bridge_1_14_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 527497616439822516223 5 7 13 near_head_bridge_1_14_01
    near_head_bridge_1_14_02))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
