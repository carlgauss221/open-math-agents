import Erdos1052Z11FarNinthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_120_checked : blockCheck 120 20 = true := by
  decide +kernel

theorem rows_140_checked : blockCheck 140 24 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows
