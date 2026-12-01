import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_01Split0
import Erdos1052Z11NearHeavyPrefixHeadsAt2446BridgeRows1_01Split1

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_1_01_all : nearHeadBridgeRange 57541523965341613 40509232342592651263 70243201813508792023 0 42 = true :=
  (@near_head_bridge_range_append 57541523965341613 40509232342592651263 70243201813508792023 0 2 40 near_head_bridge_1_01_00
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 70243201813508792023 2 1 39 near_head_bridge_1_01_01
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 70243201813508792023 3 1 38 near_head_bridge_1_01_02
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 70243201813508792023 4 2 36 near_head_bridge_1_01_03
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 70243201813508792023 6 2 34 near_head_bridge_1_01_04
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 70243201813508792023 8 3 31 near_head_bridge_1_01_05
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 70243201813508792023 11 3 28 near_head_bridge_1_01_06
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 70243201813508792023 14 5 23 near_head_bridge_1_01_07
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 70243201813508792023 19 7 16 near_head_bridge_1_01_08
    (@near_head_bridge_range_append 57541523965341613 40509232342592651263 70243201813508792023 26 13 3 near_head_bridge_1_01_09
    near_head_bridge_1_01_10))))))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
