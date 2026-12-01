import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_3_04_02 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 117845041088275939327 156 81 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_05_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 177917354031751407391 0 79 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_06_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 202913604079687311403 0 55 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_07_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 222800780807521697791 0 126 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_07_01 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 222800780807521697791 126 23 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_08_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 314422407899058274303 0 75 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
