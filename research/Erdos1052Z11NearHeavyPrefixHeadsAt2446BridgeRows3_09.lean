import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_10_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 383634630657928331263).length ≤ 29 := by
  decide +kernel

theorem near_head_bridge_3_10_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 383634630657928331263 0 4 = true := by
  decide +kernel

theorem near_head_bridge_3_10_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 383634630657928331263 4 6 = true := by
  decide +kernel

theorem near_head_bridge_3_10_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 383634630657928331263 10 9 = true := by
  decide +kernel

theorem near_head_bridge_3_10_03 : nearHeadBridgeRange 57541523968855453 40509232342592651263 383634630657928331263 19 10 = true := by
  decide +kernel

theorem near_head_bridge_3_10_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 383634630657928331263 0 29 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 383634630657928331263 0 4 25 near_head_bridge_3_10_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 383634630657928331263 4 6 19 near_head_bridge_3_10_01
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 383634630657928331263 10 9 10 near_head_bridge_3_10_02
    near_head_bridge_3_10_03)))

theorem near_head_bridge_3_11_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 487300670404803166207).length ≤ 22 := by
  decide +kernel

theorem near_head_bridge_3_11_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 487300670404803166207 0 6 = true := by
  decide +kernel

theorem near_head_bridge_3_11_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 487300670404803166207 6 9 = true := by
  decide +kernel

theorem near_head_bridge_3_11_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 487300670404803166207 15 7 = true := by
  decide +kernel

theorem near_head_bridge_3_11_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 487300670404803166207 0 22 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 487300670404803166207 0 6 16 near_head_bridge_3_11_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 487300670404803166207 6 9 7 near_head_bridge_3_11_01
    near_head_bridge_3_11_02))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
