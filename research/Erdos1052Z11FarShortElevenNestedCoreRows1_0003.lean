import Erdos1052Z11FarShortElevenNestedCoreSupport
import Erdos1052Z11FarShortElevenNestedCoreRows1_0003Left
import Erdos1052Z11FarShortElevenNestedCoreRows1_0003Right

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem nested_core_slice_1_0003 : nestedCoreCheck 57541523968855453
      (((farSmallBinaryCoreMultiplierList 57541523968855453).drop 3).take 2) = true :=
  @nested_core_slice_append 57541523968855453 3 1 1 nested_core_slice_1_0003_left nested_core_slice_1_0003_right

end OMA.Erdos1052Z11FarShortElevenPrimeNested
