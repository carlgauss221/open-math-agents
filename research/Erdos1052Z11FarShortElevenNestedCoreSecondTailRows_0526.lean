import Erdos1052Z11FarShortElevenPrimeNestedKernel

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem nested_second_tail_slice_0526 :
    nestedCoreCheck 57541523968855453 (((farSmallBinaryCoreMultiplierList 57541523968855453).drop 526).take 223) = true := by decide +kernel

end OMA.Erdos1052Z11FarShortElevenPrimeNested
