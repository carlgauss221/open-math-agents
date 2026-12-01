import Erdos1052Z11FarShortElevenNestedCoreSupport
import Erdos1052Z11FarShortElevenNestedCoreRows1_0007Left
import Erdos1052Z11FarShortElevenNestedCoreRows1_0007Right

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem nested_core_slice_1_0007 : nestedCoreCheck 57541523968855453
      (((farSmallBinaryCoreMultiplierList 57541523968855453).drop 7).take 3) = true :=
  @nested_core_slice_append 57541523968855453 7 1 2 nested_core_slice_1_0007_left nested_core_slice_1_0007_right

end OMA.Erdos1052Z11FarShortElevenPrimeNested
