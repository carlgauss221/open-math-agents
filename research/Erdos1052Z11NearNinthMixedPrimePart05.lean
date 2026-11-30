import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_00_336_checked : mixedBlockCheck 907039141 336 115 = true := by
  decide +kernel

theorem mixed_rows_00_451_checked : mixedBlockCheck 907039141 451 138 = true := by
  decide +kernel

theorem mixed_rows_01_000_checked : mixedBlockCheck 2147477503 0 5 = true := by
  decide +kernel

theorem mixed_rows_01_005_checked : mixedBlockCheck 2147477503 5 5 = true := by
  decide +kernel

theorem mixed_rows_01_010_checked : mixedBlockCheck 2147477503 10 6 = true := by
  decide +kernel

theorem mixed_rows_01_016_checked : mixedBlockCheck 2147477503 16 6 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
