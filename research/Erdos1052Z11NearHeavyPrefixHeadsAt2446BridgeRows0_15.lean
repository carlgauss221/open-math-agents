import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_23_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 1994594657339799240703).length ≤ 16 := by
  decide +kernel

theorem near_head_bridge_0_23_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1994594657339799240703 0 12 = true := by
  decide +kernel

theorem near_head_bridge_0_23_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1994594657339799240703 12 4 = true := by
  decide +kernel

theorem near_head_bridge_0_23_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 1994594657339799240703 0 16 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 1994594657339799240703 0 12 4 near_head_bridge_0_23_00
    near_head_bridge_0_23_01)

theorem near_head_bridge_0_24_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 2190080839788595206463).length ≤ 13 := by
  decide +kernel

theorem near_head_bridge_0_24_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 2190080839788595206463 0 13 = true := by
  decide +kernel

theorem near_head_bridge_0_24_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 2190080839788595206463 0 13 = true :=
  near_head_bridge_0_24_00

theorem near_head_bridge_0_25_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 2450808588881491496767).length ≤ 12 := by
  decide +kernel

theorem near_head_bridge_0_25_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 2450808588881491496767 0 12 = true := by
  decide +kernel

theorem near_head_bridge_0_25_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 2450808588881491496767 0 12 = true :=
  near_head_bridge_0_25_00

theorem near_head_bridge_0_26_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 2721148123422585257983).length ≤ 11 := by
  decide +kernel

theorem near_head_bridge_0_26_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 2721148123422585257983 0 11 = true := by
  decide +kernel

theorem near_head_bridge_0_26_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 2721148123422585257983 0 11 = true :=
  near_head_bridge_0_26_00

theorem near_head_bridge_0_27_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 3011361496229313396223).length ≤ 9 := by
  decide +kernel

theorem near_head_bridge_0_27_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 3011361496229313396223 0 9 = true := by
  decide +kernel

theorem near_head_bridge_0_27_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 3011361496229313396223 0 9 = true :=
  near_head_bridge_0_27_00

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
