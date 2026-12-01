import Erdos1052Z11FarShortElevenCatalogSupport

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)

theorem short_catalog_core_check_first :
    shortCatalogProductCheck (farSmallBinaryCoreMultiplierList 57541523965341613) = true := by
  decide +kernel

theorem short_catalog_core_check_second :
    shortCatalogProductCheck (farSmallBinaryCoreMultiplierList 57541523968855453) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
