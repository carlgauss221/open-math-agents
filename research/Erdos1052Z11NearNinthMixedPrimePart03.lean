import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_00_078_checked : mixedBlockCheck 907039141 78 11 = true := by
  decide +kernel

theorem mixed_rows_00_089_checked : mixedBlockCheck 907039141 89 12 = true := by
  decide +kernel

theorem mixed_rows_00_101_checked : mixedBlockCheck 907039141 101 13 = true := by
  decide +kernel

theorem mixed_rows_00_114_checked : mixedBlockCheck 907039141 114 14 = true := by
  decide +kernel

theorem mixed_rows_00_128_checked : mixedBlockCheck 907039141 128 16 = true := by
  decide +kernel

theorem mixed_rows_00_144_checked : mixedBlockCheck 907039141 144 18 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
