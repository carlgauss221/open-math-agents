import Erdos1052Z11ExteriorCatalogAt4043Kernel

namespace OMA.Erdos1052Z11ExteriorCatalogAt4043

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem exterior_base_4043_checked : farTwoFreeMultiplierList.all exteriorBaseCheck4043 = true := by
  decide +kernel

#print axioms exterior_base_4043_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4043
