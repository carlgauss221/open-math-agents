import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_03_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 222800780807521697791).length ≤ 41 := by
  decide +kernel

theorem near_head_bridge_0_03_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 222800780807521697791 0 1 = true := by
  decide +kernel

theorem near_head_bridge_0_03_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 222800780807521697791 1 1 = true := by
  decide +kernel

theorem near_head_bridge_0_03_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 222800780807521697791 2 1 = true := by
  decide +kernel

theorem near_head_bridge_0_03_03 : nearHeadBridgeRange 57541523965341613 25364273089539473407 222800780807521697791 3 2 = true := by
  decide +kernel

theorem near_head_bridge_0_03_04 : nearHeadBridgeRange 57541523965341613 25364273089539473407 222800780807521697791 5 2 = true := by
  decide +kernel

theorem near_head_bridge_0_03_05 : nearHeadBridgeRange 57541523965341613 25364273089539473407 222800780807521697791 7 2 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
