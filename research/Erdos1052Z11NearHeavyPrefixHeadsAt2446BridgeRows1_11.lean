import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_11_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 383634630657928331263).length ≤ 31 := by
  decide +kernel

theorem near_head_bridge_1_11_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 383634630657928331263 0 4 = true := by
  decide +kernel

theorem near_head_bridge_1_11_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 383634630657928331263 4 5 = true := by
  decide +kernel

theorem near_head_bridge_1_11_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 383634630657928331263 9 7 = true := by
  decide +kernel

theorem near_head_bridge_1_11_03 : nearHeadBridgeRange 57541523965341613 40509232342592651263 383634630657928331263 16 13 = true := by
  decide +kernel

theorem near_head_bridge_1_11_04 : nearHeadBridgeRange 57541523965341613 40509232342592651263 383634630657928331263 29 2 = true := by
  decide +kernel

theorem near_head_bridge_1_11_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 383634630657928331263 0 31 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 383634630657928331263 0 4 27 near_head_bridge_1_11_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 383634630657928331263 4 5 22 near_head_bridge_1_11_01
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 383634630657928331263 9 7 15 near_head_bridge_1_11_02
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 383634630657928331263 16 13 2 near_head_bridge_1_11_03
    near_head_bridge_1_11_04))))

theorem near_head_bridge_1_12_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 487300670404803166207).length ≤ 25 := by
  decide +kernel

theorem near_head_bridge_1_12_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 487300670404803166207 0 5 = true := by
  decide +kernel

theorem near_head_bridge_1_12_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 487300670404803166207 5 7 = true := by
  decide +kernel

theorem near_head_bridge_1_12_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 487300670404803166207 12 13 = true := by
  decide +kernel

theorem near_head_bridge_1_12_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 487300670404803166207 0 25 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 487300670404803166207 0 5 20 near_head_bridge_1_12_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 487300670404803166207 5 7 13 near_head_bridge_1_12_01
    near_head_bridge_1_12_02))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
