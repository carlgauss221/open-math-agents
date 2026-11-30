import Erdos1052Z11FarNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11FarNinthCorePrimeCatalog

open OMA.Erdos1052Z11FarNineCatalogData (farNineCoreMultiplierList)
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem far_ninth_core_chunk_15_check : farNinthCoreRowsCheck ((farNineCoreMultiplierList.drop 54).take 12) = true := by
  decide +kernel

theorem far_ninth_core_chunk_16_check : farNinthCoreRowsCheck ((farNineCoreMultiplierList.drop 66).take 20) = true := by
  decide +kernel

theorem far_ninth_core_chunk_17_check : farNinthCoreRowsCheck ((farNineCoreMultiplierList.drop 86).take 6) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarNinthCorePrimeCatalog
