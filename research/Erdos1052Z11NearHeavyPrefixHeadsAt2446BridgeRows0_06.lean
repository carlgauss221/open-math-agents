import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_06_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 383634630657928331263).length ≤ 35 := by
  decide +kernel

theorem near_head_bridge_0_06_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 383634630657928331263 0 2 = true := by
  decide +kernel

theorem near_head_bridge_0_06_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 383634630657928331263 2 2 = true := by
  decide +kernel

theorem near_head_bridge_0_06_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 383634630657928331263 4 3 = true := by
  decide +kernel

theorem near_head_bridge_0_06_03 : nearHeadBridgeRange 57541523965341613 25364273089539473407 383634630657928331263 7 4 = true := by
  decide +kernel

theorem near_head_bridge_0_06_04 : nearHeadBridgeRange 57541523965341613 25364273089539473407 383634630657928331263 11 4 = true := by
  decide +kernel

theorem near_head_bridge_0_06_05 : nearHeadBridgeRange 57541523965341613 25364273089539473407 383634630657928331263 15 7 = true := by
  decide +kernel

theorem near_head_bridge_0_06_06 : nearHeadBridgeRange 57541523965341613 25364273089539473407 383634630657928331263 22 13 = true := by
  decide +kernel

theorem near_head_bridge_0_06_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 383634630657928331263 0 35 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 383634630657928331263 0 2 33 near_head_bridge_0_06_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 383634630657928331263 2 2 31 near_head_bridge_0_06_01
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 383634630657928331263 4 3 28 near_head_bridge_0_06_02
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 383634630657928331263 7 4 24 near_head_bridge_0_06_03
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 383634630657928331263 11 4 20 near_head_bridge_0_06_04
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 383634630657928331263 15 7 13 near_head_bridge_0_06_05
    near_head_bridge_0_06_06))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
