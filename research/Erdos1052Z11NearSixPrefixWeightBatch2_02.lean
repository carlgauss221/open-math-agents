import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_2_16_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 1371287748987116736511 0 9 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_17_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 1534538522631621049663 0 4 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_18_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 1545350439897193424527 0 2 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_19_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 1684930904856882839551 0 7 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_20_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 1729323243444820508671 0 1 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_21_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 1994594657339799240703 0 1 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
