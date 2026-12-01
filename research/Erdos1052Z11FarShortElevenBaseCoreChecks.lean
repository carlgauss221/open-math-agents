import Erdos1052Z11FarShortElevenBaseCheckSupport

namespace OMA.Erdos1052Z11FarShortElevenSeedShapes

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem far_short_first_core_checked :
    (farSmallBinaryCoreMultiplierList 57541523965341613).all farShortBaseMultiplierCheck = true := by
  decide +kernel

theorem far_short_second_core_checked :
    (farSmallBinaryCoreMultiplierList 57541523968855453).all farShortBaseMultiplierCheck = true := by
  decide +kernel

end OMA.Erdos1052Z11FarShortElevenSeedShapes
