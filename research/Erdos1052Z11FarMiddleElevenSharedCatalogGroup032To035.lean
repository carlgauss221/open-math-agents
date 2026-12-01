import Erdos1052Z11FarMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem middle_shared_catalog_032 :
    sharedCatalogCheck ((farNinePrimeList.drop 444).take 35) = true := by
  decide +kernel

theorem middle_shared_catalog_033 :
    sharedCatalogCheck ((farNinePrimeList.drop 479).take 38) = true := by
  decide +kernel

theorem middle_shared_catalog_034 :
    sharedCatalogCheck ((farNinePrimeList.drop 517).take 41) = true := by
  decide +kernel

theorem middle_shared_catalog_035 :
    sharedCatalogCheck ((farNinePrimeList.drop 558).take 45) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
