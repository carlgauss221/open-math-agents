import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_2_10_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 648147725985517666303 0 90 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_11_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 891203123142730227457 0 4 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_12_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 921302829984080986111 0 34 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_13_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 935394667426513682431 0 13 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_14_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 942757631008264484863 0 6 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_15_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 1197513616878056488663 0 3 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
