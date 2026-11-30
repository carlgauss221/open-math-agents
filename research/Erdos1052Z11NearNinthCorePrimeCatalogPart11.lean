import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_42_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 45).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_43_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 46).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_44_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 47).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_45_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 48).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_46_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 50).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
