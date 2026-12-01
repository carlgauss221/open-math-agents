import Erdos1052Z11FarBinaryCatalogAt1138Support

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

set_option exponentiation.threshold 7500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorLeftFactors)

theorem binary_catalog_at_1138_two_slice_00 :
    (((twoExteriorLeftFactors.drop 0).take 8).all binaryCatalogAt1138TwoLeftCheck) = true := by
  decide +kernel

theorem binary_catalog_at_1138_two_slice_01 :
    (((twoExteriorLeftFactors.drop 8).take 8).all binaryCatalogAt1138TwoLeftCheck) = true := by
  decide +kernel

theorem binary_catalog_at_1138_two_slice_02 :
    (((twoExteriorLeftFactors.drop 16).take 8).all binaryCatalogAt1138TwoLeftCheck) = true := by
  decide +kernel

theorem binary_catalog_at_1138_two_slice_03 :
    (((twoExteriorLeftFactors.drop 24).take 8).all binaryCatalogAt1138TwoLeftCheck) = true := by
  decide +kernel


end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
