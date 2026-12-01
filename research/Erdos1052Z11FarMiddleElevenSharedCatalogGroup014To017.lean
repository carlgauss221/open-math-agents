import Erdos1052Z11FarMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem middle_shared_catalog_014 :
    sharedCatalogCheck ((farNinePrimeList.drop 85).take 11) = true := by
  decide +kernel

theorem middle_shared_catalog_015 :
    sharedCatalogCheck ((farNinePrimeList.drop 96).take 12) = true := by
  decide +kernel

theorem middle_shared_catalog_016 :
    sharedCatalogCheck ((farNinePrimeList.drop 108).take 13) = true := by
  decide +kernel

theorem middle_shared_catalog_017 :
    sharedCatalogCheck ((farNinePrimeList.drop 121).take 13) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
