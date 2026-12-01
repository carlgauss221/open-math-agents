import Erdos1052Z11FarShortElevenCatalogSupport

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorLeftFactors)

theorem short_catalog_two_slice_04 :
    (((twoExteriorLeftFactors.drop 32).take 8).all shortCatalogTwoLeftCheck) = true := by
  decide +kernel

theorem short_catalog_two_slice_05 :
    (((twoExteriorLeftFactors.drop 40).take 8).all shortCatalogTwoLeftCheck) = true := by
  decide +kernel

theorem short_catalog_two_slice_06 :
    (((twoExteriorLeftFactors.drop 48).take 8).all shortCatalogTwoLeftCheck) = true := by
  decide +kernel

theorem short_catalog_two_slice_07 :
    (((twoExteriorLeftFactors.drop 56).take 8).all shortCatalogTwoLeftCheck) = true := by
  decide +kernel


end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
