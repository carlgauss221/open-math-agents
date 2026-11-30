import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_60_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 76).take 3) = true := by
  decide +kernel

theorem near_ninth_core_chunk_61_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 79).take 4) = true := by
  decide +kernel

theorem near_ninth_core_chunk_62_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 83).take 3) = true := by
  decide +kernel

theorem near_ninth_core_chunk_63_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 86).take 3) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
