import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_00_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 111400390403704158943).length ≤ 33 := by
  decide +kernel

theorem near_head_bridge_0_00_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 111400390403704158943 0 2 = true := by
  decide +kernel

theorem near_head_bridge_0_00_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 111400390403704158943 2 3 = true := by
  decide +kernel

theorem near_head_bridge_0_00_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 111400390403704158943 5 3 = true := by
  decide +kernel

theorem near_head_bridge_0_00_03 : nearHeadBridgeRange 57541523965341613 25364273089539473407 111400390403704158943 8 4 = true := by
  decide +kernel

theorem near_head_bridge_0_00_04 : nearHeadBridgeRange 57541523965341613 25364273089539473407 111400390403704158943 12 6 = true := by
  decide +kernel

theorem near_head_bridge_0_00_05 : nearHeadBridgeRange 57541523965341613 25364273089539473407 111400390403704158943 18 13 = true := by
  decide +kernel

theorem near_head_bridge_0_00_06 : nearHeadBridgeRange 57541523965341613 25364273089539473407 111400390403704158943 31 2 = true := by
  decide +kernel

theorem near_head_bridge_0_00_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 111400390403704158943 0 33 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 111400390403704158943 0 2 31 near_head_bridge_0_00_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 111400390403704158943 2 3 28 near_head_bridge_0_00_01
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 111400390403704158943 5 3 25 near_head_bridge_0_00_02
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 111400390403704158943 8 4 21 near_head_bridge_0_00_03
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 111400390403704158943 12 6 15 near_head_bridge_0_00_04
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 111400390403704158943 18 13 2 near_head_bridge_0_00_05
    near_head_bridge_0_00_06))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
