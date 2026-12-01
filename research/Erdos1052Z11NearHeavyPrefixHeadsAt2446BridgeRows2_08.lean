import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_09_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 574669824898593973831).length ≤ 20 := by
  decide +kernel

theorem near_head_bridge_2_09_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 574669824898593973831 0 6 = true := by
  decide +kernel

theorem near_head_bridge_2_09_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 574669824898593973831 6 13 = true := by
  decide +kernel

theorem near_head_bridge_2_09_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 574669824898593973831 19 1 = true := by
  decide +kernel

theorem near_head_bridge_2_09_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 574669824898593973831 0 20 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 574669824898593973831 0 6 14 near_head_bridge_2_09_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 574669824898593973831 6 13 1 near_head_bridge_2_09_01
    near_head_bridge_2_09_02))

theorem near_head_bridge_2_10_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 648147725985517666303).length ≤ 26 := by
  decide +kernel

theorem near_head_bridge_2_10_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 648147725985517666303 0 4 = true := by
  decide +kernel

theorem near_head_bridge_2_10_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 648147725985517666303 4 6 = true := by
  decide +kernel

theorem near_head_bridge_2_10_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 648147725985517666303 10 12 = true := by
  decide +kernel

theorem near_head_bridge_2_10_03 : nearHeadBridgeRange 57541523968855453 25364273089539473407 648147725985517666303 22 4 = true := by
  decide +kernel

theorem near_head_bridge_2_10_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 648147725985517666303 0 26 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 648147725985517666303 0 4 22 near_head_bridge_2_10_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 648147725985517666303 4 6 16 near_head_bridge_2_10_01
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 648147725985517666303 10 12 4 near_head_bridge_2_10_02
    near_head_bridge_2_10_03)))

theorem near_head_bridge_2_11_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 891203123142730227457).length ≤ 20 := by
  decide +kernel

theorem near_head_bridge_2_11_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 891203123142730227457 0 7 = true := by
  decide +kernel

theorem near_head_bridge_2_11_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 891203123142730227457 7 13 = true := by
  decide +kernel

theorem near_head_bridge_2_11_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 891203123142730227457 0 20 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 891203123142730227457 0 7 13 near_head_bridge_2_11_00
    near_head_bridge_2_11_01)

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
