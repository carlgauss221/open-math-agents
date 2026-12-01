import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_032 :
    sharedCatalogCheck ((farNinePrimeList.drop 181).take 14) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_033 :
    sharedCatalogCheck ((farNinePrimeList.drop 195).take 14) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_034 :
    sharedCatalogCheck ((farNinePrimeList.drop 209).take 15) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_035 :
    sharedCatalogCheck ((farNinePrimeList.drop 224).take 16) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
