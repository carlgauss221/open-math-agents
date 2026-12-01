import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_08_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 487300670404803166207).length ≤ 29 := by
  decide +kernel

theorem near_head_bridge_0_08_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 487300670404803166207 0 3 = true := by
  decide +kernel

theorem near_head_bridge_0_08_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 487300670404803166207 3 4 = true := by
  decide +kernel

theorem near_head_bridge_0_08_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 487300670404803166207 7 5 = true := by
  decide +kernel

theorem near_head_bridge_0_08_03 : nearHeadBridgeRange 57541523965341613 25364273089539473407 487300670404803166207 12 10 = true := by
  decide +kernel

theorem near_head_bridge_0_08_04 : nearHeadBridgeRange 57541523965341613 25364273089539473407 487300670404803166207 22 7 = true := by
  decide +kernel

theorem near_head_bridge_0_08_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 487300670404803166207 0 29 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 487300670404803166207 0 3 26 near_head_bridge_0_08_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 487300670404803166207 3 4 22 near_head_bridge_0_08_01
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 487300670404803166207 7 5 17 near_head_bridge_0_08_02
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 487300670404803166207 12 10 7 near_head_bridge_0_08_03
    near_head_bridge_0_08_04))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
