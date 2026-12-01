import Erdos1052Z11FarMiddleElevenNestedKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem middle_nested_first_slice_0015 :
    nestedCoreCheck 57541523965341613 ((farSmallBinaryFirstOnlyMultipliers.drop 15).take 213) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
