import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_05_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 117845041088275939327).length ≤ 38 := by
  decide +kernel

theorem near_head_bridge_1_05_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 117845041088275939327 0 2 = true := by
  decide +kernel

theorem near_head_bridge_1_05_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 117845041088275939327 2 2 = true := by
  decide +kernel

theorem near_head_bridge_1_05_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 117845041088275939327 4 2 = true := by
  decide +kernel

theorem near_head_bridge_1_05_03 : nearHeadBridgeRange 57541523965341613 40509232342592651263 117845041088275939327 6 3 = true := by
  decide +kernel

theorem near_head_bridge_1_05_04 : nearHeadBridgeRange 57541523965341613 40509232342592651263 117845041088275939327 9 4 = true := by
  decide +kernel

theorem near_head_bridge_1_05_05 : nearHeadBridgeRange 57541523965341613 40509232342592651263 117845041088275939327 13 6 = true := by
  decide +kernel

theorem near_head_bridge_1_05_06 : nearHeadBridgeRange 57541523965341613 40509232342592651263 117845041088275939327 19 9 = true := by
  decide +kernel

theorem near_head_bridge_1_05_07 : nearHeadBridgeRange 57541523965341613 40509232342592651263 117845041088275939327 28 10 = true := by
  decide +kernel

theorem near_head_bridge_1_05_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 117845041088275939327 0 38 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 117845041088275939327 0 2 36 near_head_bridge_1_05_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 117845041088275939327 2 2 34 near_head_bridge_1_05_01
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 117845041088275939327 4 2 32 near_head_bridge_1_05_02
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 117845041088275939327 6 3 29 near_head_bridge_1_05_03
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 117845041088275939327 9 4 25 near_head_bridge_1_05_04
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 117845041088275939327 13 6 19 near_head_bridge_1_05_05
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 117845041088275939327 19 9 10 near_head_bridge_1_05_06
    near_head_bridge_1_05_07)))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
