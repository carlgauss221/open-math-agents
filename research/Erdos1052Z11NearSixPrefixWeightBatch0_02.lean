import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_0_14_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 921302829984080986111 0 38 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_15_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 935394667426513682431 0 14 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_16_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 942757631008264484863 0 7 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_17_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 1197513616878056488663 0 3 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_18_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 1371287748987116736511 0 10 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_19_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 1534538522631621049663 0 4 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
