import Erdos1052Z11HighSmallExteriorCatalogKernel

namespace OMA.Erdos1052Z11HighSmallExteriorCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 512

theorem high_small_exterior_slice_10_checked : highSmallExteriorRowSlice 145 21 = true := by
  decide +kernel

end OMA.Erdos1052Z11HighSmallExteriorCatalog
