import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_01Split0
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_01Split1

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_01_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 177917354031751407391 0 40 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 177917354031751407391 0 2 38 near_head_bridge_2_01_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 177917354031751407391 2 2 36 near_head_bridge_2_01_01
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 177917354031751407391 4 2 34 near_head_bridge_2_01_02
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 177917354031751407391 6 2 32 near_head_bridge_2_01_03
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 177917354031751407391 8 3 29 near_head_bridge_2_01_04
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 177917354031751407391 11 3 26 near_head_bridge_2_01_05
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 177917354031751407391 14 4 22 near_head_bridge_2_01_06
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 177917354031751407391 18 7 15 near_head_bridge_2_01_07
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 177917354031751407391 25 12 3 near_head_bridge_2_01_08
    near_head_bridge_2_01_09)))))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
