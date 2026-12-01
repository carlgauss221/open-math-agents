import Erdos1052Z11FarUpperMiddleElevenNestedKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem upper_middle_nested_second_slice_0002 :
    nestedCoreCheck 57541523968855453 ((farSmallBinarySecondOnlyMultipliers.drop 2).take 4) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
