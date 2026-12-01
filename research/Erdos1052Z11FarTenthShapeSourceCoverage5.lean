import Erdos1052Z11FarTenthShapeCoverage

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)

set_option maxRecDepth 35000
set_option maxHeartbeats 50000000

theorem far_tenth_shape_source_slice_229 :
    farTenthShapeSliceCheck farTenthSourceCheck farNinePrimeList 229 195 = true := by
  rfl

end OMA.Erdos1052Z11FarTenthShapeCatalog
