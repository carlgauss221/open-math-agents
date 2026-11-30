import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_76_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 145).take 6) = true := by
  decide +kernel

theorem near_ninth_core_chunk_77_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 151).take 6) = true := by
  decide +kernel

theorem near_ninth_core_chunk_78_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 157).take 7) = true := by
  decide +kernel

theorem near_ninth_core_chunk_79_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 164).take 7) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
