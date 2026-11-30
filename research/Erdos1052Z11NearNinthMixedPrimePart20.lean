import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_05_021_checked : mixedBlockCheck 16240345087 21 8 = true := by
  decide +kernel

theorem mixed_rows_05_029_checked : mixedBlockCheck 16240345087 29 9 = true := by
  decide +kernel

theorem mixed_rows_05_038_checked : mixedBlockCheck 16240345087 38 11 = true := by
  decide +kernel

theorem mixed_rows_05_049_checked : mixedBlockCheck 16240345087 49 13 = true := by
  decide +kernel

theorem mixed_rows_05_062_checked : mixedBlockCheck 16240345087 62 15 = true := by
  decide +kernel

theorem mixed_rows_05_077_checked : mixedBlockCheck 16240345087 77 18 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
