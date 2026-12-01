import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_3_04_len : (nearHeadSecondChoices 57541523968855453 40509232342592651263 117845041088275939327).length ≤ 36 := by
  decide +kernel

theorem near_head_bridge_3_04_00 : nearHeadBridgeRange 57541523968855453 40509232342592651263 117845041088275939327 0 2 = true := by
  decide +kernel

theorem near_head_bridge_3_04_01 : nearHeadBridgeRange 57541523968855453 40509232342592651263 117845041088275939327 2 2 = true := by
  decide +kernel

theorem near_head_bridge_3_04_02 : nearHeadBridgeRange 57541523968855453 40509232342592651263 117845041088275939327 4 3 = true := by
  decide +kernel

theorem near_head_bridge_3_04_03 : nearHeadBridgeRange 57541523968855453 40509232342592651263 117845041088275939327 7 4 = true := by
  decide +kernel

theorem near_head_bridge_3_04_04 : nearHeadBridgeRange 57541523968855453 40509232342592651263 117845041088275939327 11 6 = true := by
  decide +kernel

theorem near_head_bridge_3_04_05 : nearHeadBridgeRange 57541523968855453 40509232342592651263 117845041088275939327 17 9 = true := by
  decide +kernel

theorem near_head_bridge_3_04_06 : nearHeadBridgeRange 57541523968855453 40509232342592651263 117845041088275939327 26 10 = true := by
  decide +kernel

theorem near_head_bridge_3_04_all : nearHeadBridgeRange 57541523968855453 40509232342592651263 117845041088275939327 0 36 = true :=
  (@near_head_bridge_range_append 57541523968855453 40509232342592651263 117845041088275939327 0 2 34 near_head_bridge_3_04_00
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 117845041088275939327 2 2 32 near_head_bridge_3_04_01
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 117845041088275939327 4 3 29 near_head_bridge_3_04_02
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 117845041088275939327 7 4 25 near_head_bridge_3_04_03
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 117845041088275939327 11 6 19 near_head_bridge_3_04_04
    (@near_head_bridge_range_append 57541523968855453 40509232342592651263 117845041088275939327 17 9 10 near_head_bridge_3_04_05
    near_head_bridge_3_04_06))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
