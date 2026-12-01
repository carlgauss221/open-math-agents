import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_12_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 921302829984080986111).length ≤ 21 := by
  decide +kernel

theorem near_head_bridge_2_12_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 921302829984080986111 0 6 = true := by
  decide +kernel

theorem near_head_bridge_2_12_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 921302829984080986111 6 13 = true := by
  decide +kernel

theorem near_head_bridge_2_12_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 921302829984080986111 19 2 = true := by
  decide +kernel

theorem near_head_bridge_2_12_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 921302829984080986111 0 21 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 921302829984080986111 0 6 15 near_head_bridge_2_12_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 921302829984080986111 6 13 2 near_head_bridge_2_12_01
    near_head_bridge_2_12_02))

theorem near_head_bridge_2_13_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 935394667426513682431).length ≤ 20 := by
  decide +kernel

theorem near_head_bridge_2_13_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 935394667426513682431 0 7 = true := by
  decide +kernel

theorem near_head_bridge_2_13_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 935394667426513682431 7 13 = true := by
  decide +kernel

theorem near_head_bridge_2_13_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 935394667426513682431 0 20 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 935394667426513682431 0 7 13 near_head_bridge_2_13_00
    near_head_bridge_2_13_01)

theorem near_head_bridge_2_14_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 942757631008264484863).length ≤ 21 := by
  decide +kernel

theorem near_head_bridge_2_14_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 942757631008264484863 0 7 = true := by
  decide +kernel

theorem near_head_bridge_2_14_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 942757631008264484863 7 14 = true := by
  decide +kernel

theorem near_head_bridge_2_14_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 942757631008264484863 0 21 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 942757631008264484863 0 7 14 near_head_bridge_2_14_00
    near_head_bridge_2_14_01)

theorem near_head_bridge_2_15_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 1197513616878056488663).length ≤ 17 := by
  decide +kernel

theorem near_head_bridge_2_15_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1197513616878056488663 0 10 = true := by
  decide +kernel

theorem near_head_bridge_2_15_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1197513616878056488663 10 7 = true := by
  decide +kernel

theorem near_head_bridge_2_15_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 1197513616878056488663 0 17 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 1197513616878056488663 0 10 7 near_head_bridge_2_15_00
    near_head_bridge_2_15_01)

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
