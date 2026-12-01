import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_3_15_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 891203123142730227457 0 4 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_16_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 921302829984080986111 0 24 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_17_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 935394667426513682431 0 8 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_18_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 942757631008264484863 0 4 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_19_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 1197513616878056488663 0 2 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_20_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 1371287748987116736511 0 6 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
