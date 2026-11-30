import Erdos1052Z11FarNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11FarNinthCorePrimeCatalog

open OMA.Erdos1052Z11FarNineCatalogData (farNineCoreMultiplierList)
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem far_ninth_core_chunk_7_check : farNinthCoreRowsCheck ((farNineCoreMultiplierList.drop 11).take 3) = true := by
  decide +kernel

theorem far_ninth_core_chunk_8_check : farNinthCoreRowsCheck ((farNineCoreMultiplierList.drop 14).take 5) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarNinthCorePrimeCatalog
