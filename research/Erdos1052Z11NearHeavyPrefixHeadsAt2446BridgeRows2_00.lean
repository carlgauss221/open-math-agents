import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_00_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 117845041088275939327).length ≤ 36 := by
  decide +kernel

theorem near_head_bridge_2_00_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 117845041088275939327 0 2 = true := by
  decide +kernel

theorem near_head_bridge_2_00_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 117845041088275939327 2 2 = true := by
  decide +kernel

theorem near_head_bridge_2_00_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 117845041088275939327 4 2 = true := by
  decide +kernel

theorem near_head_bridge_2_00_03 : nearHeadBridgeRange 57541523968855453 25364273089539473407 117845041088275939327 6 3 = true := by
  decide +kernel

theorem near_head_bridge_2_00_04 : nearHeadBridgeRange 57541523968855453 25364273089539473407 117845041088275939327 9 4 = true := by
  decide +kernel

theorem near_head_bridge_2_00_05 : nearHeadBridgeRange 57541523968855453 25364273089539473407 117845041088275939327 13 5 = true := by
  decide +kernel

theorem near_head_bridge_2_00_06 : nearHeadBridgeRange 57541523968855453 25364273089539473407 117845041088275939327 18 8 = true := by
  decide +kernel

theorem near_head_bridge_2_00_07 : nearHeadBridgeRange 57541523968855453 25364273089539473407 117845041088275939327 26 10 = true := by
  decide +kernel

theorem near_head_bridge_2_00_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 117845041088275939327 0 36 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 117845041088275939327 0 2 34 near_head_bridge_2_00_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 117845041088275939327 2 2 32 near_head_bridge_2_00_01
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 117845041088275939327 4 2 30 near_head_bridge_2_00_02
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 117845041088275939327 6 3 27 near_head_bridge_2_00_03
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 117845041088275939327 9 4 23 near_head_bridge_2_00_04
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 117845041088275939327 13 5 18 near_head_bridge_2_00_05
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 117845041088275939327 18 8 10 near_head_bridge_2_00_06
    near_head_bridge_2_00_07)))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
