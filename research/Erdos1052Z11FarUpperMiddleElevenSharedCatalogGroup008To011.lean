import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_008 :
    sharedCatalogCheck ((farNinePrimeList.drop 19).take 3) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_009 :
    sharedCatalogCheck ((farNinePrimeList.drop 22).take 3) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_010 :
    sharedCatalogCheck ((farNinePrimeList.drop 25).take 3) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_011 :
    sharedCatalogCheck ((farNinePrimeList.drop 28).take 3) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
