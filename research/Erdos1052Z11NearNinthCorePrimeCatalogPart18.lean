import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_72_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 124).take 5) = true := by
  decide +kernel

theorem near_ninth_core_chunk_73_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 129).take 6) = true := by
  decide +kernel

theorem near_ninth_core_chunk_74_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 135).take 5) = true := by
  decide +kernel

theorem near_ninth_core_chunk_75_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 140).take 5) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
