import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_12_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 527497616439822516223).length ≤ 23 := by
  decide +kernel

theorem near_head_bridge_3_12_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 527497616439822516223 0 6 = true := by
  decide +kernel

theorem near_head_bridge_3_12_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 527497616439822516223 6 9 = true := by
  decide +kernel

theorem near_head_bridge_3_12_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 527497616439822516223 15 8 = true := by
  decide +kernel

theorem near_head_bridge_3_12_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 527497616439822516223 0 23 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 527497616439822516223 0 6 17 near_head_bridge_3_12_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 527497616439822516223 6 9 8 near_head_bridge_3_12_01
    near_head_bridge_3_12_02))

theorem near_head_bridge_3_13_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 574669824898593973831).length ≤ 16 := by
  decide +kernel

theorem near_head_bridge_3_13_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 574669824898593973831 0 9 = true := by
  decide +kernel

theorem near_head_bridge_3_13_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 574669824898593973831 9 7 = true := by
  decide +kernel

theorem near_head_bridge_3_13_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 574669824898593973831 0 16 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 574669824898593973831 0 9 7 near_head_bridge_3_13_00
    near_head_bridge_3_13_01)

theorem near_head_bridge_3_14_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 648147725985517666303).length ≤ 22 := by
  decide +kernel

theorem near_head_bridge_3_14_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 648147725985517666303 0 6 = true := by
  decide +kernel

theorem near_head_bridge_3_14_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 648147725985517666303 6 9 = true := by
  decide +kernel

theorem near_head_bridge_3_14_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 648147725985517666303 15 7 = true := by
  decide +kernel

theorem near_head_bridge_3_14_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 648147725985517666303 0 22 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 648147725985517666303 0 6 16 near_head_bridge_3_14_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 648147725985517666303 6 9 7 near_head_bridge_3_14_01
    near_head_bridge_3_14_02))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
