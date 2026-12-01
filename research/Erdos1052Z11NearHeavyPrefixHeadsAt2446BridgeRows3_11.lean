import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_15_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 891203123142730227457).length ≤ 17 := by
  decide +kernel

theorem near_head_bridge_3_15_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 891203123142730227457 0 8 = true := by
  decide +kernel

theorem near_head_bridge_3_15_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 891203123142730227457 8 9 = true := by
  decide +kernel

theorem near_head_bridge_3_15_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 891203123142730227457 0 17 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 891203123142730227457 0 8 9 near_head_bridge_3_15_00
    near_head_bridge_3_15_01)

theorem near_head_bridge_3_16_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 921302829984080986111).length ≤ 18 := by
  decide +kernel

theorem near_head_bridge_3_16_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 921302829984080986111 0 8 = true := by
  decide +kernel

theorem near_head_bridge_3_16_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 921302829984080986111 8 10 = true := by
  decide +kernel

theorem near_head_bridge_3_16_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 921302829984080986111 0 18 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 921302829984080986111 0 8 10 near_head_bridge_3_16_00
    near_head_bridge_3_16_01)

theorem near_head_bridge_3_17_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 935394667426513682431).length ≤ 17 := by
  decide +kernel

theorem near_head_bridge_3_17_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 935394667426513682431 0 9 = true := by
  decide +kernel

theorem near_head_bridge_3_17_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 935394667426513682431 9 8 = true := by
  decide +kernel

theorem near_head_bridge_3_17_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 935394667426513682431 0 17 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 935394667426513682431 0 9 8 near_head_bridge_3_17_00
    near_head_bridge_3_17_01)

theorem near_head_bridge_3_18_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 942757631008264484863).length ≤ 17 := by
  decide +kernel

theorem near_head_bridge_3_18_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 942757631008264484863 0 9 = true := by
  decide +kernel

theorem near_head_bridge_3_18_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 942757631008264484863 9 8 = true := by
  decide +kernel

theorem near_head_bridge_3_18_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 942757631008264484863 0 17 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 942757631008264484863 0 9 8 near_head_bridge_3_18_00
    near_head_bridge_3_18_01)

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
