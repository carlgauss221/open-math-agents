import Erdos1052Z11NearUpToFifthPrimeCatalogRows

namespace OMA.Erdos1052Z11NearUpToFifthPrimeCatalog

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem near_fifth_parent_rows_024_checked :
    nearFifthParentBlockCheck 24 9 = true := by
  decide +kernel

theorem near_fifth_parent_rows_033_checked :
    nearFifthParentBlockCheck 33 11 = true := by
  decide +kernel

theorem near_fifth_parent_rows_044_checked :
    nearFifthParentBlockCheck 44 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearUpToFifthPrimeCatalog
