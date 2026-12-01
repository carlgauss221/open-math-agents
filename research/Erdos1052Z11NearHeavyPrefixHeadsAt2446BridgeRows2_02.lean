import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_02Split0
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows2_02Split1

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_02_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 222800780807521697791 0 38 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 222800780807521697791 0 2 36 near_head_bridge_2_02_00
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 222800780807521697791 2 1 35 near_head_bridge_2_02_01
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 222800780807521697791 3 2 33 near_head_bridge_2_02_02
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 222800780807521697791 5 2 31 near_head_bridge_2_02_03
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 222800780807521697791 7 3 28 near_head_bridge_2_02_04
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 222800780807521697791 10 3 25 near_head_bridge_2_02_05
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 222800780807521697791 13 4 21 near_head_bridge_2_02_06
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 222800780807521697791 17 7 14 near_head_bridge_2_02_07
    (@near_head_bridge_range_append 57541523968855453 25364273089539473407 222800780807521697791 24 13 1 near_head_bridge_2_02_08
    near_head_bridge_2_02_09)))))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
