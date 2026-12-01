import Erdos1052Z11FarMiddleElevenNestedKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem middle_nested_second_slice_0039 :
    nestedCoreCheck 57541523968855453 ((farSmallBinarySecondOnlyMultipliers.drop 39).take 226) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
