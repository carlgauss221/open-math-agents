import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_036 :
    sharedCatalogCheck ((farNinePrimeList.drop 240).take 17) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_037 :
    sharedCatalogCheck ((farNinePrimeList.drop 257).take 17) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_038 :
    sharedCatalogCheck ((farNinePrimeList.drop 274).take 18) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_039 :
    sharedCatalogCheck ((farNinePrimeList.drop 292).take 19) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
