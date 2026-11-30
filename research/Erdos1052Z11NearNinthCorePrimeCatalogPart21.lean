import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_84_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 207).take 12) = true := by
  decide +kernel

theorem near_ninth_core_chunk_85_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 219).take 14) = true := by
  decide +kernel

theorem near_ninth_core_chunk_86_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 233).take 17) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
