import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_47_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 51).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_48_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 53).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_49_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 55).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_50_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 57).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
