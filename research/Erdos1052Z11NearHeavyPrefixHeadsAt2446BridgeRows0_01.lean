import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_01Split0
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows0_01Split1

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_01_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 117845041088275939327 0 40 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 117845041088275939327 0 2 38 near_head_bridge_0_01_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 117845041088275939327 2 2 36 near_head_bridge_0_01_01
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 117845041088275939327 4 2 34 near_head_bridge_0_01_02
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 117845041088275939327 6 2 32 near_head_bridge_0_01_03
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 117845041088275939327 8 2 30 near_head_bridge_0_01_04
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 117845041088275939327 10 3 27 near_head_bridge_0_01_05
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 117845041088275939327 13 4 23 near_head_bridge_0_01_06
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 117845041088275939327 17 6 17 near_head_bridge_0_01_07
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 117845041088275939327 23 10 7 near_head_bridge_0_01_08
    near_head_bridge_0_01_09)))))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
