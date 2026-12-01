import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_06_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 202913604079687311403).length ≤ 27 := by
  decide +kernel

theorem near_head_bridge_3_06_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 202913604079687311403 0 4 = true := by
  decide +kernel

theorem near_head_bridge_3_06_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 202913604079687311403 4 6 = true := by
  decide +kernel

theorem near_head_bridge_3_06_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 202913604079687311403 10 11 = true := by
  decide +kernel

theorem near_head_bridge_3_06_03 : nearHeadBridgeRange 57541523968855453 40509232342592651263 202913604079687311403 21 6 = true := by
  decide +kernel

theorem near_head_bridge_3_06_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 202913604079687311403 0 27 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 202913604079687311403 0 4 23 near_head_bridge_3_06_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 202913604079687311403 4 6 17 near_head_bridge_3_06_01
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 202913604079687311403 10 11 6 near_head_bridge_3_06_02
    near_head_bridge_3_06_03)))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
