import Erdos1052Z11ExteriorCatalogAt4045Kernel

namespace OMA.Erdos1052Z11ExteriorCatalogAt4045

open OMA.Erdos1052Z11ExteriorCatalogAt4045Data (exteriorPrimeCatalog4045)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem exterior_link_4045_checked : exteriorPrimeCatalog4045.all exteriorLinkCheck4045 = true := by
  decide +kernel

#print axioms exterior_link_4045_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4045
