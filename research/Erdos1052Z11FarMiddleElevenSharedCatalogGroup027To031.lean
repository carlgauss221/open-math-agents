import Erdos1052Z11FarMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem middle_shared_catalog_027 :
    sharedCatalogCheck ((farNinePrimeList.drop 299).take 25) = true := by
  decide +kernel

theorem middle_shared_catalog_028 :
    sharedCatalogCheck ((farNinePrimeList.drop 324).take 27) = true := by
  decide +kernel

theorem middle_shared_catalog_029 :
    sharedCatalogCheck ((farNinePrimeList.drop 351).take 29) = true := by
  decide +kernel

theorem middle_shared_catalog_030 :
    sharedCatalogCheck ((farNinePrimeList.drop 380).take 31) = true := by
  decide +kernel

theorem middle_shared_catalog_031 :
    sharedCatalogCheck ((farNinePrimeList.drop 411).take 33) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
