import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_3_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 2).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_4_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 3).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_5_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 4).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
