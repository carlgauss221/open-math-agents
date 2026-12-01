import Erdos1052Z11FarMiddleElevenBaseCheckSupport

namespace OMA.Erdos1052Z11FarMiddleElevenBaseChecks

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

theorem far_middle_first_blocks_24_checked :
    (List.range' 24 8).all (fun i =>
      middleElevenEarlierBlockCheck 57541523965341613 oneExteriorParentBlocks[i]!) = true := by
  decide +kernel

theorem far_middle_second_blocks_24_checked :
    (List.range' 24 8).all (fun i =>
      middleElevenEarlierBlockCheck 57541523968855453 oneExteriorParentBlocks[i]!) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenBaseChecks
