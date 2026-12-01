import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_3_00_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 62331255119565671263 0 87 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_01_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 70243201813508792023 0 126 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_02_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 81018465710462545231 0 99 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_03_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 104485412229994807747 0 79 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_04_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 117845041088275939327 0 67 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_04_01 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 117845041088275939327 67 89 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
