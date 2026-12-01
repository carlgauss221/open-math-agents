import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_14_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 921302829984080986111).length ≤ 23 := by
  decide +kernel

theorem near_head_bridge_0_14_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 921302829984080986111 0 5 = true := by
  decide +kernel

theorem near_head_bridge_0_14_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 921302829984080986111 5 9 = true := by
  decide +kernel

theorem near_head_bridge_0_14_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 921302829984080986111 14 9 = true := by
  decide +kernel

theorem near_head_bridge_0_14_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 921302829984080986111 0 23 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 921302829984080986111 0 5 18 near_head_bridge_0_14_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 921302829984080986111 5 9 9 near_head_bridge_0_14_01
    near_head_bridge_0_14_02))

theorem near_head_bridge_0_15_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 935394667426513682431).length ≤ 22 := by
  decide +kernel

theorem near_head_bridge_0_15_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 935394667426513682431 0 6 = true := by
  decide +kernel

theorem near_head_bridge_0_15_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 935394667426513682431 6 11 = true := by
  decide +kernel

theorem near_head_bridge_0_15_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 935394667426513682431 17 5 = true := by
  decide +kernel

theorem near_head_bridge_0_15_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 935394667426513682431 0 22 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 935394667426513682431 0 6 16 near_head_bridge_0_15_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 935394667426513682431 6 11 5 near_head_bridge_0_15_01
    near_head_bridge_0_15_02))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
