import Erdos1052Z11FiveLargeElevenResidueWindowKernel

namespace OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 60000

theorem residue_window_checked_17 :
    checkElevenResidueWindow 17408 1024 = true := by
  decide +kernel

theorem residue_window_checked_18 :
    checkElevenResidueWindow 18432 1024 = true := by
  decide +kernel

theorem residue_window_checked_19 :
    checkElevenResidueWindow 19456 1024 = true := by
  decide +kernel

theorem residue_window_checked_20 :
    checkElevenResidueWindow 20480 1024 = true := by
  decide +kernel

end OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues
