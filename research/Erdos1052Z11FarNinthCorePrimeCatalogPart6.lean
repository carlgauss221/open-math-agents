import Erdos1052Z11FarNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11FarNinthCorePrimeCatalog

open OMA.Erdos1052Z11FarNineCatalogData (farNineCoreMultiplierList)
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem far_ninth_core_chunk_11_check : farNinthCoreRowsCheck ((farNineCoreMultiplierList.drop 29).take 5) = true := by
  decide +kernel

theorem far_ninth_core_chunk_12_check : farNinthCoreRowsCheck ((farNineCoreMultiplierList.drop 34).take 5) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarNinthCorePrimeCatalog
