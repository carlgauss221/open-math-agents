import Erdos1052Z11FarMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem middle_shared_catalog_018 :
    sharedCatalogCheck ((farNinePrimeList.drop 134).take 14) = true := by
  decide +kernel

theorem middle_shared_catalog_019 :
    sharedCatalogCheck ((farNinePrimeList.drop 148).take 15) = true := by
  decide +kernel

theorem middle_shared_catalog_020 :
    sharedCatalogCheck ((farNinePrimeList.drop 163).take 16) = true := by
  decide +kernel

theorem middle_shared_catalog_021 :
    sharedCatalogCheck ((farNinePrimeList.drop 179).take 17) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
