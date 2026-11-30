import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_28_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 28).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_29_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 29).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_30_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 30).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_31_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 31).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
