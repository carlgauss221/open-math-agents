import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_02_043_checked : mixedBlockCheck 2147483647 43 9 = true := by
  decide +kernel

theorem mixed_rows_02_052_checked : mixedBlockCheck 2147483647 52 10 = true := by
  decide +kernel

theorem mixed_rows_02_062_checked : mixedBlockCheck 2147483647 62 11 = true := by
  decide +kernel

theorem mixed_rows_02_073_checked : mixedBlockCheck 2147483647 73 12 = true := by
  decide +kernel

theorem mixed_rows_02_085_checked : mixedBlockCheck 2147483647 85 13 = true := by
  decide +kernel

theorem mixed_rows_02_098_checked : mixedBlockCheck 2147483647 98 15 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
