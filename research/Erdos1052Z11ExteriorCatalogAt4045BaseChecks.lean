import Erdos1052Z11ExteriorCatalogAt4045Kernel

namespace OMA.Erdos1052Z11ExteriorCatalogAt4045

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem exterior_base_4045_checked : farTwoFreeMultiplierList.all exteriorBaseCheck4045 = true := by
  decide +kernel

#print axioms exterior_base_4045_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4045
