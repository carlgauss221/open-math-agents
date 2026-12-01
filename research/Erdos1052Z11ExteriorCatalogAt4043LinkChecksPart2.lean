import Erdos1052Z11ExteriorCatalogAt4043Kernel

namespace OMA.Erdos1052Z11ExteriorCatalogAt4043

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem exterior_link_part_2_4043_checked : exteriorLinkSlice4043 512 256 = true := by
  decide +kernel

end OMA.Erdos1052Z11ExteriorCatalogAt4043
