import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_01_05 : nearHeadBridgeRange 57541523965341613 25364273089539473407 117845041088275939327 10 3 = true := by
  decide +kernel

theorem near_head_bridge_0_01_06 : nearHeadBridgeRange 57541523965341613 25364273089539473407 117845041088275939327 13 4 = true := by
  decide +kernel

theorem near_head_bridge_0_01_07 : nearHeadBridgeRange 57541523965341613 25364273089539473407 117845041088275939327 17 6 = true := by
  decide +kernel

theorem near_head_bridge_0_01_08 : nearHeadBridgeRange 57541523965341613 25364273089539473407 117845041088275939327 23 10 = true := by
  decide +kernel

theorem near_head_bridge_0_01_09 : nearHeadBridgeRange 57541523965341613 25364273089539473407 117845041088275939327 33 7 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
