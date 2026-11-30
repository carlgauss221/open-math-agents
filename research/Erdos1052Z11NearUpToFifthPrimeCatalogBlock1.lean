import Erdos1052Z11NearUpToFifthPrimeCatalogRows

namespace OMA.Erdos1052Z11NearUpToFifthPrimeCatalog

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem near_fifth_parent_rows_000_checked :
    nearFifthParentBlockCheck 0 8 = true := by
  decide +kernel

theorem near_fifth_parent_rows_008_checked :
    nearFifthParentBlockCheck 8 7 = true := by
  decide +kernel

theorem near_fifth_parent_rows_015_checked :
    nearFifthParentBlockCheck 15 9 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearUpToFifthPrimeCatalog
