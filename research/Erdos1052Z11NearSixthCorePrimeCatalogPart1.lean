import Erdos1052Z11NearSixthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSixthCorePrimeCatalog

open OMA.Erdos1052Z11NearSixCatalogData (sixthCoreMultiplierList)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_sixth_core_chunk_1_check :
    nearSixthCoreRowsCheck (sixthCoreMultiplierList.take 2) = true := by
  decide +kernel

theorem near_sixth_core_chunk_2_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 2).take 1) = true := by
  decide +kernel

theorem near_sixth_core_chunk_3_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 3).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixthCorePrimeCatalog
