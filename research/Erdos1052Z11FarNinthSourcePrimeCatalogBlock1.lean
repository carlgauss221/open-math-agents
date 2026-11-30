import Erdos1052Z11FarNinthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_000_checked : blockCheck 0 7 = true := by
  decide +kernel

theorem rows_007_checked : blockCheck 7 6 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows
