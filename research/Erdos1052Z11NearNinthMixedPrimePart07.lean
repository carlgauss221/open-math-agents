import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_01_073_checked : mixedBlockCheck 2147477503 73 12 = true := by
  decide +kernel

theorem mixed_rows_01_085_checked : mixedBlockCheck 2147477503 85 14 = true := by
  decide +kernel

theorem mixed_rows_01_099_checked : mixedBlockCheck 2147477503 99 15 = true := by
  decide +kernel

theorem mixed_rows_01_114_checked : mixedBlockCheck 2147477503 114 17 = true := by
  decide +kernel

theorem mixed_rows_01_131_checked : mixedBlockCheck 2147477503 131 19 = true := by
  decide +kernel

theorem mixed_rows_01_150_checked : mixedBlockCheck 2147477503 150 23 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
