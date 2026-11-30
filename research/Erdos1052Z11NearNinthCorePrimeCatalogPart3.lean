import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_6_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 5).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_7_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 6).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_8_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 7).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
