import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_68_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 105).take 5) = true := by
  decide +kernel

theorem near_ninth_core_chunk_69_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 110).take 4) = true := by
  decide +kernel

theorem near_ninth_core_chunk_70_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 114).take 6) = true := by
  decide +kernel

theorem near_ninth_core_chunk_71_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 120).take 4) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
