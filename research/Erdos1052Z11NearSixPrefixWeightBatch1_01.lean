import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_1_04_01 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 111400390403704158943 105 17 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_05_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 117845041088275939327 0 63 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_05_01 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 117845041088275939327 63 71 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_05_02 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 117845041088275939327 134 97 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_05_03 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 117845041088275939327 231 51 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_06_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 177917354031751407391 0 91 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
