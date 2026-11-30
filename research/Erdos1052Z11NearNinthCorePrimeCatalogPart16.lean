import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_64_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 89).take 5) = true := by
  decide +kernel

theorem near_ninth_core_chunk_65_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 94).take 4) = true := by
  decide +kernel

theorem near_ninth_core_chunk_66_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 98).take 4) = true := by
  decide +kernel

theorem near_ninth_core_chunk_67_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 102).take 3) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
