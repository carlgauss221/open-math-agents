import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_1_07_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 202913604079687311403 0 66 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_08_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 222800780807521697791 0 96 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_08_01 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 222800780807521697791 96 86 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_09_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 314422407899058274303 0 95 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_10_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 342821937246779184127 0 59 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_11_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 383634630657928331263 0 99 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
