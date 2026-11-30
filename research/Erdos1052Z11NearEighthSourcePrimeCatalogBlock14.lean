import Erdos1052Z11NearEighthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearEighthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_167_checked : blockCheck 167 11 = true := by
  decide +kernel

theorem rows_178_checked : blockCheck 178 14 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthSourcePrimeCatalogRows
