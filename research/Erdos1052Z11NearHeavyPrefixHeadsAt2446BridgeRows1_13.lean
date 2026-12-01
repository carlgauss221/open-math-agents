import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_15_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 574669824898593973831).length ≤ 19 := by
  decide +kernel

theorem near_head_bridge_1_15_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 574669824898593973831 0 7 = true := by
  decide +kernel

theorem near_head_bridge_1_15_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 574669824898593973831 7 12 = true := by
  decide +kernel

theorem near_head_bridge_1_15_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 574669824898593973831 0 19 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 574669824898593973831 0 7 12 near_head_bridge_1_15_00
    near_head_bridge_1_15_01)

theorem near_head_bridge_1_16_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 648147725985517666303).length ≤ 24 := by
  decide +kernel

theorem near_head_bridge_1_16_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 648147725985517666303 0 5 = true := by
  decide +kernel

theorem near_head_bridge_1_16_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 648147725985517666303 5 7 = true := by
  decide +kernel

theorem near_head_bridge_1_16_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 648147725985517666303 12 12 = true := by
  decide +kernel

theorem near_head_bridge_1_16_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 648147725985517666303 0 24 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 648147725985517666303 0 5 19 near_head_bridge_1_16_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 648147725985517666303 5 7 12 near_head_bridge_1_16_01
    near_head_bridge_1_16_02))

theorem near_head_bridge_1_17_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 842465452428012702013).length ≤ 21 := by
  decide +kernel

theorem near_head_bridge_1_17_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 842465452428012702013 0 7 = true := by
  decide +kernel

theorem near_head_bridge_1_17_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 842465452428012702013 7 12 = true := by
  decide +kernel

theorem near_head_bridge_1_17_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 842465452428012702013 19 2 = true := by
  decide +kernel

theorem near_head_bridge_1_17_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 842465452428012702013 0 21 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 842465452428012702013 0 7 14 near_head_bridge_1_17_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 842465452428012702013 7 12 2 near_head_bridge_1_17_01
    near_head_bridge_1_17_02))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
