import Erdos1052Z11FarUpperMiddleElevenBaseCheckSupport

namespace OMA.Erdos1052Z11FarUpperMiddleElevenBaseChecks

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

theorem far_upper_middle_first_blocks_28_checked :
    (List.range' 28 4).all (fun i =>
      upperMiddleElevenEarlierBlockCheck 57541523965341613 oneExteriorParentBlocks[i]!) = true := by
  decide +kernel

theorem far_upper_middle_second_blocks_28_checked :
    (List.range' 28 4).all (fun i =>
      upperMiddleElevenEarlierBlockCheck 57541523968855453 oneExteriorParentBlocks[i]!) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenBaseChecks
