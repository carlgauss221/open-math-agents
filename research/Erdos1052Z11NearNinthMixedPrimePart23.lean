import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_06_052_checked : mixedBlockCheck 27437936767 52 13 = true := by
  decide +kernel

theorem mixed_rows_06_065_checked : mixedBlockCheck 27437936767 65 18 = true := by
  decide +kernel

theorem mixed_rows_06_083_checked : mixedBlockCheck 27437936767 83 23 = true := by
  decide +kernel

theorem mixed_rows_06_106_checked : mixedBlockCheck 27437936767 106 28 = true := by
  decide +kernel

theorem mixed_rows_06_134_checked : mixedBlockCheck 27437936767 134 37 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
