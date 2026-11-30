import Erdos1052Z11NearNinthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_0115_checked : blockCheck 115 8 = true := by
  decide +kernel

theorem rows_0123_checked : blockCheck 123 8 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows
