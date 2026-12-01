import Erdos1052Z11FarMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem middle_shared_catalog_022 :
    sharedCatalogCheck ((farNinePrimeList.drop 196).take 18) = true := by
  decide +kernel

theorem middle_shared_catalog_023 :
    sharedCatalogCheck ((farNinePrimeList.drop 214).take 19) = true := by
  decide +kernel

theorem middle_shared_catalog_024 :
    sharedCatalogCheck ((farNinePrimeList.drop 233).take 21) = true := by
  decide +kernel

theorem middle_shared_catalog_025 :
    sharedCatalogCheck ((farNinePrimeList.drop 254).take 22) = true := by
  decide +kernel

theorem middle_shared_catalog_026 :
    sharedCatalogCheck ((farNinePrimeList.drop 276).take 23) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
