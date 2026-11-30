import Erdos1052Z11NearUpToFifthPrimeCatalogRows

namespace OMA.Erdos1052Z11NearUpToFifthPrimeCatalog

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem near_fifth_parent_rows_056_checked :
    nearFifthParentBlockCheck 56 17 = true := by
  decide +kernel

theorem near_fifth_parent_rows_073_checked :
    nearFifthParentBlockCheck 73 18 = true := by
  decide +kernel

theorem near_fifth_parent_rows_091_checked :
    nearFifthParentBlockCheck 91 24 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearUpToFifthPrimeCatalog
