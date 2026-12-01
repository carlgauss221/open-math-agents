import Erdos1052Z11FarShortElevenNestedCoreTransfer

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem nested_second_extra_slice_0017 :
    nestedSecondExtraCheck ((farSmallBinaryCommonMultipliers.drop 17).take 8) = true := by decide +kernel

end OMA.Erdos1052Z11FarShortElevenPrimeNested
