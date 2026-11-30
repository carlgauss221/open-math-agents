import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_87_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 250).take 20) = true := by
  decide +kernel

theorem near_ninth_core_chunk_88_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 270).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_89_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 271).take 20) = true := by
  decide +kernel

theorem near_ninth_core_chunk_90_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 291).take 7) = true := by
  decide +kernel

theorem near_ninth_core_chunk_91_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 298).take 20) = true := by
  decide +kernel

theorem near_ninth_core_chunk_92_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 318).take 20) = true := by
  decide +kernel

theorem near_ninth_core_chunk_93_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 338).take 3) = true := by
  decide +kernel

theorem near_ninth_core_chunk_94_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 341).take 20) = true := by
  decide +kernel

theorem near_ninth_core_chunk_95_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 361).take 20) = true := by
  decide +kernel

theorem near_ninth_core_chunk_96_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 381).take 20) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
