import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_00_000_checked : mixedBlockCheck 907039141 0 4 = true := by
  decide +kernel

theorem mixed_rows_00_004_checked : mixedBlockCheck 907039141 4 5 = true := by
  decide +kernel

theorem mixed_rows_00_009_checked : mixedBlockCheck 907039141 9 5 = true := by
  decide +kernel

theorem mixed_rows_00_014_checked : mixedBlockCheck 907039141 14 5 = true := by
  decide +kernel

theorem mixed_rows_00_019_checked : mixedBlockCheck 907039141 19 6 = true := by
  decide +kernel

theorem mixed_rows_00_025_checked : mixedBlockCheck 907039141 25 6 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
