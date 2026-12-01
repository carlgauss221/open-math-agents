import Erdos1052Z11NearHeavyPrefixHeadsAt2446Bridge

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem near_head_bridge_2_16_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 1371287748987116736511).length ≤ 17 := by
  decide +kernel

theorem near_head_bridge_2_16_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1371287748987116736511 0 9 = true := by
  decide +kernel

theorem near_head_bridge_2_16_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1371287748987116736511 9 8 = true := by
  decide +kernel

theorem near_head_bridge_2_16_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 1371287748987116736511 0 17 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 1371287748987116736511 0 9 8 near_head_bridge_2_16_00
    near_head_bridge_2_16_01)

theorem near_head_bridge_2_17_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 1534538522631621049663).length ≤ 17 := by
  decide +kernel

theorem near_head_bridge_2_17_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1534538522631621049663 0 10 = true := by
  decide +kernel

theorem near_head_bridge_2_17_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1534538522631621049663 10 7 = true := by
  decide +kernel

theorem near_head_bridge_2_17_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 1534538522631621049663 0 17 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 1534538522631621049663 0 10 7 near_head_bridge_2_17_00
    near_head_bridge_2_17_01)

theorem near_head_bridge_2_18_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 1545350439897193424527).length ≤ 16 := by
  decide +kernel

theorem near_head_bridge_2_18_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1545350439897193424527 0 11 = true := by
  decide +kernel

theorem near_head_bridge_2_18_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1545350439897193424527 11 5 = true := by
  decide +kernel

theorem near_head_bridge_2_18_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 1545350439897193424527 0 16 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 1545350439897193424527 0 11 5 near_head_bridge_2_18_00
    near_head_bridge_2_18_01)

theorem near_head_bridge_2_19_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 1684930904856882839551).length ≤ 16 := by
  decide +kernel

theorem near_head_bridge_2_19_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1684930904856882839551 0 11 = true := by
  decide +kernel

theorem near_head_bridge_2_19_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1684930904856882839551 11 5 = true := by
  decide +kernel

theorem near_head_bridge_2_19_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 1684930904856882839551 0 16 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 1684930904856882839551 0 11 5 near_head_bridge_2_19_00
    near_head_bridge_2_19_01)

theorem near_head_bridge_2_20_len : (nearHeadSecondChoices 57541523968855453 25364273089539473407 1729323243444820508671).length ≤ 15 := by
  decide +kernel

theorem near_head_bridge_2_20_00 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1729323243444820508671 0 12 = true := by
  decide +kernel

theorem near_head_bridge_2_20_01 : nearHeadBridgeRange 57541523968855453 25364273089539473407 1729323243444820508671 12 3 = true := by
  decide +kernel

theorem near_head_bridge_2_20_all : nearHeadBridgeRange 57541523968855453 25364273089539473407 1729323243444820508671 0 15 = true :=
  (@near_head_bridge_range_append 57541523968855453 25364273089539473407 1729323243444820508671 0 12 3 near_head_bridge_2_20_00
    near_head_bridge_2_20_01)

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
