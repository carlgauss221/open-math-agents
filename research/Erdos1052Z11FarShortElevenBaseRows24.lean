import Erdos1052Z11FarShortElevenBaseCheckSupport

namespace OMA.Erdos1052Z11FarShortElevenSeedShapes

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

theorem far_short_first_blocks_24_checked :
    (List.range' 24 8).all (fun i =>
      farShortEarlierBlockCheck 57541523965341613 oneExteriorParentBlocks[i]!) = true := by
  decide +kernel

theorem far_short_second_blocks_24_checked :
    (List.range' 24 8).all (fun i =>
      farShortEarlierBlockCheck 57541523968855453 oneExteriorParentBlocks[i]!) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarShortElevenSeedShapes
