import Erdos1052Z11NearNinthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_1386_checked : blockCheck 1386 32 = true := by
  decide +kernel

theorem rows_1418_checked : blockCheck 1418 34 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows
