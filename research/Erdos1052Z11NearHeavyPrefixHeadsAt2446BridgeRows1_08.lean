import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_08_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 222800780807521697791).length ≤ 35 := by
  decide +kernel

theorem near_head_bridge_1_08_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 222800780807521697791 0 3 = true := by
  decide +kernel

theorem near_head_bridge_1_08_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 222800780807521697791 3 4 = true := by
  decide +kernel

theorem near_head_bridge_1_08_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 222800780807521697791 7 5 = true := by
  decide +kernel

theorem near_head_bridge_1_08_03 : nearHeadBridgeRange 57541523965341613 40509232342592651263 222800780807521697791 12 7 = true := by
  decide +kernel

theorem near_head_bridge_1_08_04 : nearHeadBridgeRange 57541523965341613 40509232342592651263 222800780807521697791 19 13 = true := by
  decide +kernel

theorem near_head_bridge_1_08_05 : nearHeadBridgeRange 57541523965341613 40509232342592651263 222800780807521697791 32 3 = true := by
  decide +kernel

theorem near_head_bridge_1_08_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 222800780807521697791 0 35 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 222800780807521697791 0 3 32 near_head_bridge_1_08_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 222800780807521697791 3 4 28 near_head_bridge_1_08_01
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 222800780807521697791 7 5 23 near_head_bridge_1_08_02
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 222800780807521697791 12 7 16 near_head_bridge_1_08_03
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 222800780807521697791 19 13 3 near_head_bridge_1_08_04
    near_head_bridge_1_08_05)))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
