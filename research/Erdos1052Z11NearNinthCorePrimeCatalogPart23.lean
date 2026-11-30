import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_97_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 401).take 20) = true := by
  decide +kernel

theorem near_ninth_core_chunk_98_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 421).take 3) = true := by
  decide +kernel

theorem near_ninth_core_chunk_99_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 424).take 20) = true := by
  decide +kernel

theorem near_ninth_core_chunk_100_check :
    nearNinthCoreRowsCheck (ninthCoreMultipliers.drop 444) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
