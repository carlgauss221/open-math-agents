import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_08_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 314422407899058274303).length ≤ 29 := by
  decide +kernel

theorem near_head_bridge_3_08_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 314422407899058274303 0 4 = true := by
  decide +kernel

theorem near_head_bridge_3_08_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 314422407899058274303 4 6 = true := by
  decide +kernel

theorem near_head_bridge_3_08_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 314422407899058274303 10 9 = true := by
  decide +kernel

theorem near_head_bridge_3_08_03 : nearHeadBridgeRange 57541523968855453 40509232342592651263 314422407899058274303 19 10 = true := by
  decide +kernel

theorem near_head_bridge_3_08_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 314422407899058274303 0 29 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 314422407899058274303 0 4 25 near_head_bridge_3_08_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 314422407899058274303 4 6 19 near_head_bridge_3_08_01
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 314422407899058274303 10 9 10 near_head_bridge_3_08_02
    near_head_bridge_3_08_03)))

theorem near_head_bridge_3_09_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 342821937246779184127).length ≤ 27 := by
  decide +kernel

theorem near_head_bridge_3_09_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 342821937246779184127 0 5 = true := by
  decide +kernel

theorem near_head_bridge_3_09_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 342821937246779184127 5 7 = true := by
  decide +kernel

theorem near_head_bridge_3_09_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 342821937246779184127 12 13 = true := by
  decide +kernel

theorem near_head_bridge_3_09_03 : nearHeadBridgeRange 57541523968855453 40509232342592651263 342821937246779184127 25 2 = true := by
  decide +kernel

theorem near_head_bridge_3_09_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 342821937246779184127 0 27 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 342821937246779184127 0 5 22 near_head_bridge_3_09_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 342821937246779184127 5 7 15 near_head_bridge_3_09_01
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 342821937246779184127 12 13 2 near_head_bridge_3_09_02
    near_head_bridge_3_09_03)))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
