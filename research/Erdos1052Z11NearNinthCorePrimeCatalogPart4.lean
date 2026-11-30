import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_9_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 8).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_10_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 9).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_11_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 10).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
