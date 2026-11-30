import Erdos1052Z11NearSixthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSixthCorePrimeCatalog

open OMA.Erdos1052Z11NearSixCatalogData (sixthCoreMultiplierList)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_sixth_core_chunk_13_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 40).take 6) = true := by
  decide +kernel

theorem near_sixth_core_chunk_14_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 46).take 9) = true := by
  decide +kernel

theorem near_sixth_core_chunk_15_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 55).take 14) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixthCorePrimeCatalog
