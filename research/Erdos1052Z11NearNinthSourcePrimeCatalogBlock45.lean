import Erdos1052Z11NearNinthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_1198_checked : blockCheck 1198 31 = true := by
  decide +kernel

theorem rows_1229_checked : blockCheck 1229 30 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows
