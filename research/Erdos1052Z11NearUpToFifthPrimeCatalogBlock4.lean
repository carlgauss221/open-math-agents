import Erdos1052Z11NearUpToFifthPrimeCatalogRows

namespace OMA.Erdos1052Z11NearUpToFifthPrimeCatalog

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem near_fifth_parent_rows_115_checked :
    nearFifthParentBlockCheck 115 37 = true := by
  decide +kernel

theorem near_fifth_parent_rows_152_checked :
    nearFifthParentBlockCheck 152 63 = true := by
  decide +kernel

theorem near_fifth_parent_rows_215_checked :
    nearFifthParentBlockCheck 215 41 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearUpToFifthPrimeCatalog
