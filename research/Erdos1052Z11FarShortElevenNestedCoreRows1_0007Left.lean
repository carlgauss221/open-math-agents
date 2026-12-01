import Erdos1052Z11FarShortElevenPrimeNestedKernel

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem nested_core_slice_1_0007_left : nestedCoreCheck 57541523968855453
      (((farSmallBinaryCoreMultiplierList 57541523968855453).drop 7).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarShortElevenPrimeNested
