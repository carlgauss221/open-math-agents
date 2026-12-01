import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_05_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 342821937246779184127).length ≤ 32 := by
  decide +kernel

theorem near_head_bridge_0_05_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 342821937246779184127 0 2 = true := by
  decide +kernel

theorem near_head_bridge_0_05_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 342821937246779184127 2 3 = true := by
  decide +kernel

theorem near_head_bridge_0_05_02 : nearHeadBridgeRange 57541523965341613 25364273089539473407 342821937246779184127 5 3 = true := by
  decide +kernel

theorem near_head_bridge_0_05_03 : nearHeadBridgeRange 57541523965341613 25364273089539473407 342821937246779184127 8 4 = true := by
  decide +kernel

theorem near_head_bridge_0_05_04 : nearHeadBridgeRange 57541523965341613 25364273089539473407 342821937246779184127 12 6 = true := by
  decide +kernel

theorem near_head_bridge_0_05_05 : nearHeadBridgeRange 57541523965341613 25364273089539473407 342821937246779184127 18 13 = true := by
  decide +kernel

theorem near_head_bridge_0_05_06 : nearHeadBridgeRange 57541523965341613 25364273089539473407 342821937246779184127 31 1 = true := by
  decide +kernel

theorem near_head_bridge_0_05_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 342821937246779184127 0 32 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 342821937246779184127 0 2 30 near_head_bridge_0_05_00
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 342821937246779184127 2 3 27 near_head_bridge_0_05_01
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 342821937246779184127 5 3 24 near_head_bridge_0_05_02
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 342821937246779184127 8 4 20 near_head_bridge_0_05_03
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 342821937246779184127 12 6 14 near_head_bridge_0_05_04
    (@near_head_bridge_range_append 57541523965341613 25364273089539473407 342821937246779184127 18 13 1 near_head_bridge_0_05_05
    near_head_bridge_0_05_06))))))

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
