import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_02_005_checked : mixedBlockCheck 2147483647 5 5 = true := by
  decide +kernel

theorem mixed_rows_02_010_checked : mixedBlockCheck 2147483647 10 6 = true := by
  decide +kernel

theorem mixed_rows_02_016_checked : mixedBlockCheck 2147483647 16 6 = true := by
  decide +kernel

theorem mixed_rows_02_022_checked : mixedBlockCheck 2147483647 22 6 = true := by
  decide +kernel

theorem mixed_rows_02_028_checked : mixedBlockCheck 2147483647 28 7 = true := by
  decide +kernel

theorem mixed_rows_02_035_checked : mixedBlockCheck 2147483647 35 8 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
