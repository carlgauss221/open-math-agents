import Erdos1052Z11NearSixthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSixthCorePrimeCatalog

open OMA.Erdos1052Z11NearSixCatalogData (sixthCoreMultiplierList)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_sixth_core_chunk_16_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 69).take 20) = true := by
  decide +kernel

theorem near_sixth_core_chunk_17_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 89).take 14) = true := by
  decide +kernel

theorem near_sixth_core_chunk_18_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 103).take 20) = true := by
  decide +kernel

theorem near_sixth_core_chunk_19_check :
    nearSixthCoreRowsCheck (sixthCoreMultiplierList.drop 123) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixthCorePrimeCatalog
