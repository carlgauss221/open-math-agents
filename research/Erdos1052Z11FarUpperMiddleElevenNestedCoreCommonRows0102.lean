import Erdos1052Z11FarUpperMiddleElevenNestedKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem upper_middle_nested_common_slice_0102 :
    nestedCoreCheck 57541523965341613 ((farSmallBinaryCommonMultipliers.drop 102).take 382) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
