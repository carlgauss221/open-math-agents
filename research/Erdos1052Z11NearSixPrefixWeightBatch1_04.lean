import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_1_17_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 842465452428012702013 0 4 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_18_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 921302829984080986111 0 27 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_19_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 935394667426513682431 0 8 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_20_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 942757631008264484863 0 5 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_21_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 1197513616878056488663 0 2 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_22_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 1371287748987116736511 0 7 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
