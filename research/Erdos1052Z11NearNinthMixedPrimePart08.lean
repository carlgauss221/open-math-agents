import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_01_173_checked : mixedBlockCheck 2147477503 173 27 = true := by
  decide +kernel

theorem mixed_rows_01_200_checked : mixedBlockCheck 2147477503 200 34 = true := by
  decide +kernel

theorem mixed_rows_01_234_checked : mixedBlockCheck 2147477503 234 52 = true := by
  decide +kernel

theorem mixed_rows_01_286_checked : mixedBlockCheck 2147477503 286 98 = true := by
  decide +kernel

theorem mixed_rows_01_384_checked : mixedBlockCheck 2147477503 384 146 = true := by
  decide +kernel

theorem mixed_rows_02_000_checked : mixedBlockCheck 2147483647 0 5 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
