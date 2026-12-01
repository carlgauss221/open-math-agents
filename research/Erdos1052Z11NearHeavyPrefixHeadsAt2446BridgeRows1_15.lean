import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_22_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 1360574061077725959937).length ≤ 14 := by
  decide +kernel

theorem near_head_bridge_1_22_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 1360574061077725959937 0 13 = true := by
  decide +kernel

theorem near_head_bridge_1_22_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 1360574061077725959937 13 1 = true := by
  decide +kernel

theorem near_head_bridge_1_22_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 1360574061077725959937 0 14 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 1360574061077725959937 0 13 1 near_head_bridge_1_22_00
    near_head_bridge_1_22_01)

theorem near_head_bridge_1_23_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 1371287748987116736511).length ≤ 17 := by
  decide +kernel

theorem near_head_bridge_1_23_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 1371287748987116736511 0 10 = true := by
  decide +kernel

theorem near_head_bridge_1_23_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 1371287748987116736511 10 7 = true := by
  decide +kernel

theorem near_head_bridge_1_23_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 1371287748987116736511 0 17 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 1371287748987116736511 0 10 7 near_head_bridge_1_23_00
    near_head_bridge_1_23_01)

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
