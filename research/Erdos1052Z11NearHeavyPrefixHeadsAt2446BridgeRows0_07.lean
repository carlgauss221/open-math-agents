import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_07_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 421232720687428272127).length ≤ 32 := by
  decide +kernel

theorem near_head_bridge_0_07_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 421232720687428272127 0 3 = true := by
  decide +kernel

theorem near_head_bridge_0_07_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 421232720687428272127 3 3 = true := by
  decide +kernel

theorem near_head_bridge_0_07_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 421232720687428272127 6 4 = true := by
  decide +kernel

theorem near_head_bridge_0_07_03 : nearHeadBridgeRange 57541523965341613 25364273089539473407 421232720687428272127 10 5 = true := by
  decide +kernel

theorem near_head_bridge_0_07_04 : nearHeadBridgeRange 57541523965341613 25364273089539473407 421232720687428272127 15 10 = true := by
  decide +kernel

theorem near_head_bridge_0_07_05 : nearHeadBridgeRange 57541523965341613 25364273089539473407 421232720687428272127 25 7 = true := by
  decide +kernel

theorem near_head_bridge_0_07_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 421232720687428272127 0 32 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 421232720687428272127 0 3 29 near_head_bridge_0_07_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 421232720687428272127 3 3 26 near_head_bridge_0_07_01
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 421232720687428272127 6 4 22 near_head_bridge_0_07_02
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 421232720687428272127 10 5 17 near_head_bridge_0_07_03
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 421232720687428272127 15 10 7 near_head_bridge_0_07_04
    near_head_bridge_0_07_05)))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
