import Erdos1052Z11FarNinthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_064_checked : blockCheck 64 11 = true := by
  decide +kernel

theorem rows_075_checked : blockCheck 75 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows
