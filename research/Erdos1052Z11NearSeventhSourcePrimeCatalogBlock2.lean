import Erdos1052Z11NearSeventhSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_011_checked : blockCheck 11 6 = true := by
  decide +kernel

theorem rows_017_checked : blockCheck 17 6 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows
