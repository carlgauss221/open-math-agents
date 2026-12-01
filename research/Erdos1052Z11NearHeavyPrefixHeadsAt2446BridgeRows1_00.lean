import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_00_len : (nearHeadSecondChoices 57541523965341613 40509232342592651263 62331255119565671263).length ≤ 33 := by
  decide +kernel

theorem near_head_bridge_1_00_00 : nearHeadBridgeRange 57541523965341613 40509232342592651263 62331255119565671263 0 2 = true := by
  decide +kernel

theorem near_head_bridge_1_00_01 : nearHeadBridgeRange 57541523965341613 40509232342592651263 62331255119565671263 2 2 = true := by
  decide +kernel

theorem near_head_bridge_1_00_02 : nearHeadBridgeRange 57541523965341613 40509232342592651263 62331255119565671263 4 3 = true := by
  decide +kernel

theorem near_head_bridge_1_00_03 : nearHeadBridgeRange 57541523965341613 40509232342592651263 62331255119565671263 7 4 = true := by
  decide +kernel

theorem near_head_bridge_1_00_04 : nearHeadBridgeRange 57541523965341613 40509232342592651263 62331255119565671263 11 5 = true := by
  decide +kernel

theorem near_head_bridge_1_00_05 : nearHeadBridgeRange 57541523965341613 40509232342592651263 62331255119565671263 16 9 = true := by
  decide +kernel

theorem near_head_bridge_1_00_06 : nearHeadBridgeRange 57541523965341613 40509232342592651263 62331255119565671263 25 8 = true := by
  decide +kernel

theorem near_head_bridge_1_00_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 62331255119565671263 0 33 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 62331255119565671263 0 2 31 near_head_bridge_1_00_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 62331255119565671263 2 2 29 near_head_bridge_1_00_01
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 62331255119565671263 4 3 26 near_head_bridge_1_00_02
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 62331255119565671263 7 4 22 near_head_bridge_1_00_03
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 62331255119565671263 11 5 17 near_head_bridge_1_00_04
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 62331255119565671263 16 9 8 near_head_bridge_1_00_05
    near_head_bridge_1_00_06))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
