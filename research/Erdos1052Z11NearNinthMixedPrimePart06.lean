import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_01_022_checked : mixedBlockCheck 2147477503 22 6 = true := by
  decide +kernel

theorem mixed_rows_01_028_checked : mixedBlockCheck 2147477503 28 7 = true := by
  decide +kernel

theorem mixed_rows_01_035_checked : mixedBlockCheck 2147477503 35 8 = true := by
  decide +kernel

theorem mixed_rows_01_043_checked : mixedBlockCheck 2147477503 43 9 = true := by
  decide +kernel

theorem mixed_rows_01_052_checked : mixedBlockCheck 2147477503 52 10 = true := by
  decide +kernel

theorem mixed_rows_01_062_checked : mixedBlockCheck 2147477503 62 11 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
