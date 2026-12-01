import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_16_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 942757631008264484863).length ≤ 23 := by
  decide +kernel

theorem near_head_bridge_0_16_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 942757631008264484863 0 6 = true := by
  decide +kernel

theorem near_head_bridge_0_16_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 942757631008264484863 6 11 = true := by
  decide +kernel

theorem near_head_bridge_0_16_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 942757631008264484863 17 6 = true := by
  decide +kernel

theorem near_head_bridge_0_16_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 942757631008264484863 0 23 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 942757631008264484863 0 6 17 near_head_bridge_0_16_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 942757631008264484863 6 11 6 near_head_bridge_0_16_01
    near_head_bridge_0_16_02))

theorem near_head_bridge_0_17_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 1197513616878056488663).length ≤ 19 := by
  decide +kernel

theorem near_head_bridge_0_17_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1197513616878056488663 0 8 = true := by
  decide +kernel

theorem near_head_bridge_0_17_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1197513616878056488663 8 11 = true := by
  decide +kernel

theorem near_head_bridge_0_17_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 1197513616878056488663 0 19 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 1197513616878056488663 0 8 11 near_head_bridge_0_17_00
    near_head_bridge_0_17_01)

theorem near_head_bridge_0_18_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 1371287748987116736511).length ≤ 19 := by
  decide +kernel

theorem near_head_bridge_0_18_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1371287748987116736511 0 7 = true := by
  decide +kernel

theorem near_head_bridge_0_18_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1371287748987116736511 7 12 = true := by
  decide +kernel

theorem near_head_bridge_0_18_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 1371287748987116736511 0 19 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 1371287748987116736511 0 7 12 near_head_bridge_0_18_00
    near_head_bridge_0_18_01)

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
