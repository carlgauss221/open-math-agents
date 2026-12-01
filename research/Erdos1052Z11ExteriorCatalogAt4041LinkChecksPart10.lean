import Erdos1052Z11ExteriorCatalogAt4041Kernel

namespace OMA.Erdos1052Z11ExteriorCatalogAt4041

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

theorem exterior_link_part_10_4041_checked : exteriorLinkSlice4041 2560 256 = true := by
  decide +kernel

end OMA.Erdos1052Z11ExteriorCatalogAt4041
