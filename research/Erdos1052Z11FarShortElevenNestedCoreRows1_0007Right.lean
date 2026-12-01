import Erdos1052Z11FarShortElevenPrimeNestedKernel

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem nested_core_slice_1_0007_right : nestedCoreCheck 57541523968855453
      (((farSmallBinaryCoreMultiplierList 57541523968855453).drop 8).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarShortElevenPrimeNested
