import Erdos1052Z11FarMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem middle_shared_catalog_006 :
    sharedCatalogCheck ((farNinePrimeList.drop 25).take 5) = true := by
  decide +kernel

theorem middle_shared_catalog_007 :
    sharedCatalogCheck ((farNinePrimeList.drop 30).take 6) = true := by
  decide +kernel

theorem middle_shared_catalog_008 :
    sharedCatalogCheck ((farNinePrimeList.drop 36).take 6) = true := by
  decide +kernel

theorem middle_shared_catalog_009 :
    sharedCatalogCheck ((farNinePrimeList.drop 42).take 7) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
