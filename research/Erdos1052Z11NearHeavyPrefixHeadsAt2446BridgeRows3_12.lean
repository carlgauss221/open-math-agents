import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_19_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 1197513616878056488663).length ≤ 15 := by
  decide +kernel

theorem near_head_bridge_3_19_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 1197513616878056488663 0 10 = true := by
  decide +kernel

theorem near_head_bridge_3_19_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 1197513616878056488663 10 5 = true := by
  decide +kernel

theorem near_head_bridge_3_19_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 1197513616878056488663 0 15 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 1197513616878056488663 0 10 5 near_head_bridge_3_19_00
    near_head_bridge_3_19_01)

theorem near_head_bridge_3_20_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 1360574061077725959937).length ≤ 12 := by
  decide +kernel

theorem near_head_bridge_3_20_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 1360574061077725959937 0 12 = true := by
  decide +kernel

theorem near_head_bridge_3_20_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 1360574061077725959937 0 12 = true :=
  near_head_bridge_3_20_00

theorem near_head_bridge_3_21_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 1371287748987116736511).length ≤ 15 := by
  decide +kernel

theorem near_head_bridge_3_21_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 1371287748987116736511 0 11 = true := by
  decide +kernel

theorem near_head_bridge_3_21_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 1371287748987116736511 11 4 = true := by
  decide +kernel

theorem near_head_bridge_3_21_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 1371287748987116736511 0 15 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 1371287748987116736511 0 11 4 near_head_bridge_3_21_00
    near_head_bridge_3_21_01)

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
