import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_06_171_checked : mixedBlockCheck 27437936767 171 51 = true := by
  decide +kernel

theorem mixed_rows_06_222_checked : mixedBlockCheck 27437936767 222 142 = true := by
  decide +kernel

theorem mixed_rows_07_000_checked : mixedBlockCheck 165030587263 0 8 = true := by
  decide +kernel

theorem mixed_rows_07_008_checked : mixedBlockCheck 165030587263 8 10 = true := by
  decide +kernel

theorem mixed_rows_07_018_checked : mixedBlockCheck 165030587263 18 12 = true := by
  decide +kernel

theorem mixed_rows_07_030_checked : mixedBlockCheck 165030587263 30 14 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
