import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_10_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 527497616439822516223).length ≤ 28 := by
  decide +kernel

theorem near_head_bridge_0_10_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 527497616439822516223 0 3 = true := by
  decide +kernel

theorem near_head_bridge_0_10_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 527497616439822516223 3 4 = true := by
  decide +kernel

theorem near_head_bridge_0_10_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 527497616439822516223 7 6 = true := by
  decide +kernel

theorem near_head_bridge_0_10_03 : nearHeadBridgeRange 57541523965341613 25364273089539473407 527497616439822516223 13 13 = true := by
  decide +kernel

theorem near_head_bridge_0_10_04 : nearHeadBridgeRange 57541523965341613 25364273089539473407 527497616439822516223 26 2 = true := by
  decide +kernel

theorem near_head_bridge_0_10_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 527497616439822516223 0 28 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 527497616439822516223 0 3 25 near_head_bridge_0_10_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 527497616439822516223 3 4 21 near_head_bridge_0_10_01
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 527497616439822516223 7 6 15 near_head_bridge_0_10_02
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 527497616439822516223 13 13 2 near_head_bridge_0_10_03
    near_head_bridge_0_10_04))))

theorem near_head_bridge_0_11_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 574669824898593973831).length ≤ 24 := by
  decide +kernel

theorem near_head_bridge_0_11_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 574669824898593973831 0 4 = true := by
  decide +kernel

theorem near_head_bridge_0_11_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 574669824898593973831 4 7 = true := by
  decide +kernel

theorem near_head_bridge_0_11_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 574669824898593973831 11 13 = true := by
  decide +kernel

theorem near_head_bridge_0_11_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 574669824898593973831 0 24 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 574669824898593973831 0 4 20 near_head_bridge_0_11_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 574669824898593973831 4 7 13 near_head_bridge_0_11_01
    near_head_bridge_0_11_02))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
