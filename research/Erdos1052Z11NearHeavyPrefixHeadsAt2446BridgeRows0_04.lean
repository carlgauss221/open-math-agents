import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_04_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 314422407899058274303).length ≤ 35 := by
  decide +kernel

theorem near_head_bridge_0_04_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 314422407899058274303 0 2 = true := by
  decide +kernel

theorem near_head_bridge_0_04_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 314422407899058274303 2 2 = true := by
  decide +kernel

theorem near_head_bridge_0_04_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 314422407899058274303 4 3 = true := by
  decide +kernel

theorem near_head_bridge_0_04_03 : nearHeadBridgeRange 57541523965341613 25364273089539473407 314422407899058274303 7 3 = true := by
  decide +kernel

theorem near_head_bridge_0_04_04 : nearHeadBridgeRange 57541523965341613 25364273089539473407 314422407899058274303 10 4 = true := by
  decide +kernel

theorem near_head_bridge_0_04_05 : nearHeadBridgeRange 57541523965341613 25364273089539473407 314422407899058274303 14 6 = true := by
  decide +kernel

theorem near_head_bridge_0_04_06 : nearHeadBridgeRange 57541523965341613 25364273089539473407 314422407899058274303 20 12 = true := by
  decide +kernel

theorem near_head_bridge_0_04_07 : nearHeadBridgeRange 57541523965341613 25364273089539473407 314422407899058274303 32 3 = true := by
  decide +kernel

theorem near_head_bridge_0_04_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 314422407899058274303 0 35 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 314422407899058274303 0 2 33 near_head_bridge_0_04_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 314422407899058274303 2 2 31 near_head_bridge_0_04_01
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 314422407899058274303 4 3 28 near_head_bridge_0_04_02
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 314422407899058274303 7 3 25 near_head_bridge_0_04_03
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 314422407899058274303 10 4 21 near_head_bridge_0_04_04
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 314422407899058274303 14 6 15 near_head_bridge_0_04_05
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 314422407899058274303 20 12 3 near_head_bridge_0_04_06
    near_head_bridge_0_04_07)))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
