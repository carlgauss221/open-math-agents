import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_09_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 498650091216252698623).length ≤ 28 := by
  decide +kernel

theorem near_head_bridge_0_09_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 498650091216252698623 0 3 = true := by
  decide +kernel

theorem near_head_bridge_0_09_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 498650091216252698623 3 4 = true := by
  decide +kernel

theorem near_head_bridge_0_09_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 498650091216252698623 7 6 = true := by
  decide +kernel

theorem near_head_bridge_0_09_03 : nearHeadBridgeRange 57541523965341613 25364273089539473407 498650091216252698623 13 14 = true := by
  decide +kernel

theorem near_head_bridge_0_09_04 : nearHeadBridgeRange 57541523965341613 25364273089539473407 498650091216252698623 27 1 = true := by
  decide +kernel

theorem near_head_bridge_0_09_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 498650091216252698623 0 28 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 498650091216252698623 0 3 25 near_head_bridge_0_09_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 498650091216252698623 3 4 21 near_head_bridge_0_09_01
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 498650091216252698623 7 6 15 near_head_bridge_0_09_02
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 498650091216252698623 13 14 1 near_head_bridge_0_09_03
    near_head_bridge_0_09_04))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
