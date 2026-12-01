import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_18_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 921302829984080986111).length ≤ 20 := by
  decide +kernel

theorem near_head_bridge_1_18_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 921302829984080986111 0 7 = true := by
  decide +kernel

theorem near_head_bridge_1_18_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 921302829984080986111 7 13 = true := by
  decide +kernel

theorem near_head_bridge_1_18_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 921302829984080986111 0 20 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 921302829984080986111 0 7 13 near_head_bridge_1_18_00
    near_head_bridge_1_18_01)

theorem near_head_bridge_1_19_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 935394667426513682431).length ≤ 19 := by
  decide +kernel

theorem near_head_bridge_1_19_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 935394667426513682431 0 8 = true := by
  decide +kernel

theorem near_head_bridge_1_19_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 935394667426513682431 8 11 = true := by
  decide +kernel

theorem near_head_bridge_1_19_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 935394667426513682431 0 19 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 935394667426513682431 0 8 11 near_head_bridge_1_19_00
    near_head_bridge_1_19_01)

theorem near_head_bridge_1_20_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 942757631008264484863).length ≤ 19 := by
  decide +kernel

theorem near_head_bridge_1_20_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 942757631008264484863 0 8 = true := by
  decide +kernel

theorem near_head_bridge_1_20_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 942757631008264484863 8 11 = true := by
  decide +kernel

theorem near_head_bridge_1_20_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 942757631008264484863 0 19 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 942757631008264484863 0 8 11 near_head_bridge_1_20_00
    near_head_bridge_1_20_01)

theorem near_head_bridge_1_21_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 1197513616878056488663).length ≤ 17 := by
  decide +kernel

theorem near_head_bridge_1_21_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 1197513616878056488663 0 9 = true := by
  decide +kernel

theorem near_head_bridge_1_21_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 1197513616878056488663 9 8 = true := by
  decide +kernel

theorem near_head_bridge_1_21_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 1197513616878056488663 0 17 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 1197513616878056488663 0 9 8 near_head_bridge_1_21_00
    near_head_bridge_1_21_01)

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
