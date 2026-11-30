import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_00_162_checked : mixedBlockCheck 907039141 162 21 = true := by
  decide +kernel

theorem mixed_rows_00_183_checked : mixedBlockCheck 907039141 183 25 = true := by
  decide +kernel

theorem mixed_rows_00_208_checked : mixedBlockCheck 907039141 208 31 = true := by
  decide +kernel

theorem mixed_rows_00_239_checked : mixedBlockCheck 907039141 239 40 = true := by
  decide +kernel

theorem mixed_rows_00_279_checked : mixedBlockCheck 907039141 279 57 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
