import Erdos1052Z11FarMiddleElevenNestedCoreTransfer

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem middle_nested_extra_slice_0032 :
    nestedSecondExtraCheck ((farSmallBinaryCommonMultipliers.drop 32).take 38) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
