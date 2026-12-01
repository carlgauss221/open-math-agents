import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_1_00_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 62331255119565671263 0 98 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_01_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 70243201813508792023 0 106 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_01_01 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 70243201813508792023 106 35 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_02_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 81018465710462545231 0 114 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_03_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 104485412229994807747 0 92 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_04_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 111400390403704158943 0 105 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
