import Erdos1052Z11NearNinthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_1032_checked : blockCheck 1032 27 = true := by
  decide +kernel

theorem rows_1059_checked : blockCheck 1059 30 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows
