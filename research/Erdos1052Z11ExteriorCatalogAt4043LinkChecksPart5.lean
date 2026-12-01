import Erdos1052Z11ExteriorCatalogAt4043Kernel

namespace OMA.Erdos1052Z11ExteriorCatalogAt4043

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem exterior_link_part_5_4043_checked : exteriorLinkSlice4043 1280 256 = true := by
  decide +kernel

end OMA.Erdos1052Z11ExteriorCatalogAt4043
