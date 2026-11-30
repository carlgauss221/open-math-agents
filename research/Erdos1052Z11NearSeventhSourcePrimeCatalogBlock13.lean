import Erdos1052Z11NearSeventhSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_346_checked : blockCheck 346 51 = true := by
  decide +kernel

theorem rows_397_checked : blockCheck 397 78 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows
