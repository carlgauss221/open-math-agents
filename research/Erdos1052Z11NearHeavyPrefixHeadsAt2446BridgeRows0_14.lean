import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_0_19_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 1534538522631621049663).length ≤ 19 := by
  decide +kernel

theorem near_head_bridge_0_19_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1534538522631621049663 0 8 = true := by
  decide +kernel

theorem near_head_bridge_0_19_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1534538522631621049663 8 11 = true := by
  decide +kernel

theorem near_head_bridge_0_19_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 1534538522631621049663 0 19 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 1534538522631621049663 0 8 11 near_head_bridge_0_19_00
    near_head_bridge_0_19_01)

theorem near_head_bridge_0_20_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 1545350439897193424527).length ≤ 18 := by
  decide +kernel

theorem near_head_bridge_0_20_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1545350439897193424527 0 9 = true := by
  decide +kernel

theorem near_head_bridge_0_20_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1545350439897193424527 9 9 = true := by
  decide +kernel

theorem near_head_bridge_0_20_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 1545350439897193424527 0 18 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 1545350439897193424527 0 9 9 near_head_bridge_0_20_00
    near_head_bridge_0_20_01)

theorem near_head_bridge_0_21_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 1684930904856882839551).length ≤ 18 := by
  decide +kernel

theorem near_head_bridge_0_21_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1684930904856882839551 0 9 = true := by
  decide +kernel

theorem near_head_bridge_0_21_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1684930904856882839551 9 9 = true := by
  decide +kernel

theorem near_head_bridge_0_21_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 1684930904856882839551 0 18 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 1684930904856882839551 0 9 9 near_head_bridge_0_21_00
    near_head_bridge_0_21_01)

theorem near_head_bridge_0_22_len : (nearHeadSecondChoices 57541523965341613 25364273089539473407 1729323243444820508671).length ≤ 17 := by
  decide +kernel

theorem near_head_bridge_0_22_00 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1729323243444820508671 0 10 = true := by
  decide +kernel

theorem near_head_bridge_0_22_01 : nearHeadBridgeRange 57541523965341613 25364273089539473407 1729323243444820508671 10 7 = true := by
  decide +kernel

theorem near_head_bridge_0_22_all : nearHeadBridgeRange 57541523965341613 25364273089539473407 1729323243444820508671 0 17 = true :=
  (@near_head_bridge_range_append 57541523965341613 25364273089539473407 1729323243444820508671 0 10 7 near_head_bridge_0_22_00
    near_head_bridge_0_22_01)

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
