import Erdos1052Z11FarMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem middle_shared_catalog_010 :
    sharedCatalogCheck ((farNinePrimeList.drop 49).take 8) = true := by
  decide +kernel

theorem middle_shared_catalog_011 :
    sharedCatalogCheck ((farNinePrimeList.drop 57).take 9) = true := by
  decide +kernel

theorem middle_shared_catalog_012 :
    sharedCatalogCheck ((farNinePrimeList.drop 66).take 9) = true := by
  decide +kernel

theorem middle_shared_catalog_013 :
    sharedCatalogCheck ((farNinePrimeList.drop 75).take 10) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
