import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_07_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 487300670404803166207).length ≤ 25 := by
  decide +kernel

theorem near_head_bridge_2_07_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 487300670404803166207 0 4 = true := by
  decide +kernel

theorem near_head_bridge_2_07_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 487300670404803166207 4 5 = true := by
  decide +kernel

theorem near_head_bridge_2_07_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 487300670404803166207 9 11 = true := by
  decide +kernel

theorem near_head_bridge_2_07_03 : nearHeadBridgeRange 57541523968855453 25364273089539473407 487300670404803166207 20 5 = true := by
  decide +kernel

theorem near_head_bridge_2_07_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 487300670404803166207 0 25 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 487300670404803166207 0 4 21 near_head_bridge_2_07_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 487300670404803166207 4 5 16 near_head_bridge_2_07_01
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 487300670404803166207 9 11 5 near_head_bridge_2_07_02
    near_head_bridge_2_07_03)))

theorem near_head_bridge_2_08_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 527497616439822516223).length ≤ 25 := by
  decide +kernel

theorem near_head_bridge_2_08_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 527497616439822516223 0 4 = true := by
  decide +kernel

theorem near_head_bridge_2_08_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 527497616439822516223 4 6 = true := by
  decide +kernel

theorem near_head_bridge_2_08_02 : nearHeadBridgeRange 57541523968855453 25364273089539473407 527497616439822516223 10 12 = true := by
  decide +kernel

theorem near_head_bridge_2_08_03 : nearHeadBridgeRange 57541523968855453 25364273089539473407 527497616439822516223 22 3 = true := by
  decide +kernel

theorem near_head_bridge_2_08_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 527497616439822516223 0 25 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 527497616439822516223 0 4 21 near_head_bridge_2_08_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 527497616439822516223 4 6 15 near_head_bridge_2_08_01
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 527497616439822516223 10 12 3 near_head_bridge_2_08_02
    near_head_bridge_2_08_03)))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
