import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_1_check :
    nearNinthCoreRowsCheck (ninthCoreMultipliers.take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_2_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 1).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
