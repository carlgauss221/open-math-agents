import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_51_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 59).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_52_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 61).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_53_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 63).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_54_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 65).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
