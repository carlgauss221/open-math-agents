import Erdos1052Z11NearSeventhSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_107_checked : blockCheck 107 13 = true := by
  decide +kernel

theorem rows_120_checked : blockCheck 120 15 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows
