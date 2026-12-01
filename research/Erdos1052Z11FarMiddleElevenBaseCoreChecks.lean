import Erdos1052Z11FarMiddleElevenBaseCheckSupport

namespace OMA.Erdos1052Z11FarMiddleElevenBaseChecks

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem far_middle_first_core_checked :
    (farSmallBinaryCoreMultiplierList 57541523965341613).all middleElevenBaseMultiplierCheck = true := by
  decide +kernel

theorem far_middle_second_core_checked :
    (farSmallBinaryCoreMultiplierList 57541523968855453).all middleElevenBaseMultiplierCheck = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenBaseChecks
