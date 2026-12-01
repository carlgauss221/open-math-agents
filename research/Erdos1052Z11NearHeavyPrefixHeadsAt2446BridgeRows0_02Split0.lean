import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_02_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 177917354031751407391).length ≤ 43 := by
  decide +kernel

theorem near_head_bridge_0_02_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 177917354031751407391 0 2 = true := by
  decide +kernel

theorem near_head_bridge_0_02_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 177917354031751407391 2 1 = true := by
  decide +kernel

theorem near_head_bridge_0_02_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 177917354031751407391 3 2 = true := by
  decide +kernel

theorem near_head_bridge_0_02_03 : nearHeadBridgeRange 57541523965341613 25364273089539473407 177917354031751407391 5 2 = true := by
  decide +kernel

theorem near_head_bridge_0_02_04 : nearHeadBridgeRange 57541523965341613 25364273089539473407 177917354031751407391 7 2 = true := by
  decide +kernel

theorem near_head_bridge_0_02_05 : nearHeadBridgeRange 57541523965341613 25364273089539473407 177917354031751407391 9 2 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
