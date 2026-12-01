import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_12_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 648147725985517666303).length ≤ 29 := by
  decide +kernel

theorem near_head_bridge_0_12_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 648147725985517666303 0 3 = true := by
  decide +kernel

theorem near_head_bridge_0_12_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 648147725985517666303 3 4 = true := by
  decide +kernel

theorem near_head_bridge_0_12_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 648147725985517666303 7 6 = true := by
  decide +kernel

theorem near_head_bridge_0_12_03 : nearHeadBridgeRange 57541523965341613 25364273089539473407 648147725985517666303 13 13 = true := by
  decide +kernel

theorem near_head_bridge_0_12_04 : nearHeadBridgeRange 57541523965341613 25364273089539473407 648147725985517666303 26 3 = true := by
  decide +kernel

theorem near_head_bridge_0_12_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 648147725985517666303 0 29 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 648147725985517666303 0 3 26 near_head_bridge_0_12_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 648147725985517666303 3 4 22 near_head_bridge_0_12_01
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 648147725985517666303 7 6 16 near_head_bridge_0_12_02
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 648147725985517666303 13 13 3 near_head_bridge_0_12_03
    near_head_bridge_0_12_04))))

theorem near_head_bridge_0_13_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 842465452428012702013).length ≤ 24 := by
  decide +kernel

theorem near_head_bridge_0_13_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 842465452428012702013 0 5 = true := by
  decide +kernel

theorem near_head_bridge_0_13_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 842465452428012702013 5 8 = true := by
  decide +kernel

theorem near_head_bridge_0_13_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 842465452428012702013 13 11 = true := by
  decide +kernel

theorem near_head_bridge_0_13_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 842465452428012702013 0 24 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 842465452428012702013 0 5 19 near_head_bridge_0_13_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 842465452428012702013 5 8 11 near_head_bridge_0_13_01
    near_head_bridge_0_13_02))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
