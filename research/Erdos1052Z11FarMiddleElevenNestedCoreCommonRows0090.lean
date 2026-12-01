import Erdos1052Z11FarMiddleElevenNestedKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem middle_nested_common_slice_0090 :
    nestedCoreCheck 57541523965341613 ((farSmallBinaryCommonMultipliers.drop 90).take 296) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
