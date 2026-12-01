import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_01_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 70243201813508792023).length ≤ 42 := by
  decide +kernel

theorem near_head_bridge_1_01_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 70243201813508792023 0 2 = true := by
  decide +kernel

theorem near_head_bridge_1_01_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 70243201813508792023 2 1 = true := by
  decide +kernel

theorem near_head_bridge_1_01_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 70243201813508792023 3 1 = true := by
  decide +kernel

theorem near_head_bridge_1_01_03 : nearHeadBridgeRange 57541523965341613 40509232342592651263 70243201813508792023 4 2 = true := by
  decide +kernel

theorem near_head_bridge_1_01_04 : nearHeadBridgeRange 57541523965341613 40509232342592651263 70243201813508792023 6 2 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
