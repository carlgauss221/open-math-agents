import Erdos1052Z11NearNinthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_0204_checked : blockCheck 204 9 = true := by
  decide +kernel

theorem rows_0213_checked : blockCheck 213 10 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows
