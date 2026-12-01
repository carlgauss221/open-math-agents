import Erdos1052Z11FarBinaryCatalogAt1138Support

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

set_option exponentiation.threshold 7500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorLeftFactors)

theorem binary_catalog_at_1138_two_slice_04 :
    (((twoExteriorLeftFactors.drop 32).take 8).all binaryCatalogAt1138TwoLeftCheck) = true := by
  decide +kernel

theorem binary_catalog_at_1138_two_slice_05 :
    (((twoExteriorLeftFactors.drop 40).take 8).all binaryCatalogAt1138TwoLeftCheck) = true := by
  decide +kernel

theorem binary_catalog_at_1138_two_slice_06 :
    (((twoExteriorLeftFactors.drop 48).take 8).all binaryCatalogAt1138TwoLeftCheck) = true := by
  decide +kernel

theorem binary_catalog_at_1138_two_slice_07 :
    (((twoExteriorLeftFactors.drop 56).take 8).all binaryCatalogAt1138TwoLeftCheck) = true := by
  decide +kernel


end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
