import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_048 :
    sharedCatalogCheck ((farNinePrimeList.drop 514).take 32) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_049 :
    sharedCatalogCheck ((farNinePrimeList.drop 546).take 35) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_050 :
    sharedCatalogCheck ((farNinePrimeList.drop 581).take 38) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_051 :
    sharedCatalogCheck ((farNinePrimeList.drop 619).take 40) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
