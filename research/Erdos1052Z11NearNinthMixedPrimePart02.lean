import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_00_031_checked : mixedBlockCheck 907039141 31 6 = true := by
  decide +kernel

theorem mixed_rows_00_037_checked : mixedBlockCheck 907039141 37 7 = true := by
  decide +kernel

theorem mixed_rows_00_044_checked : mixedBlockCheck 907039141 44 7 = true := by
  decide +kernel

theorem mixed_rows_00_051_checked : mixedBlockCheck 907039141 51 8 = true := by
  decide +kernel

theorem mixed_rows_00_059_checked : mixedBlockCheck 907039141 59 9 = true := by
  decide +kernel

theorem mixed_rows_00_068_checked : mixedBlockCheck 907039141 68 10 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
