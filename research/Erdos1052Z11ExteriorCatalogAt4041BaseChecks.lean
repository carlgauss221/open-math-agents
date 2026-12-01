import Erdos1052Z11ExteriorCatalogAt4041Kernel

namespace OMA.Erdos1052Z11ExteriorCatalogAt4041

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

theorem exterior_base_4041_checked : farTwoFreeMultiplierList.all exteriorBaseCheck4041 = true := by
  decide +kernel

#print axioms exterior_base_4041_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4041
