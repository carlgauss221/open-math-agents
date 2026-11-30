import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_02_113_checked : mixedBlockCheck 2147483647 113 17 = true := by
  decide +kernel

theorem mixed_rows_02_130_checked : mixedBlockCheck 2147483647 130 19 = true := by
  decide +kernel

theorem mixed_rows_02_149_checked : mixedBlockCheck 2147483647 149 23 = true := by
  decide +kernel

theorem mixed_rows_02_172_checked : mixedBlockCheck 2147483647 172 28 = true := by
  decide +kernel

theorem mixed_rows_02_200_checked : mixedBlockCheck 2147483647 200 36 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
