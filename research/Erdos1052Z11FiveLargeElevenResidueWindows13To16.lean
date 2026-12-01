import Erdos1052Z11FiveLargeElevenResidueWindowKernel

namespace OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 60000

theorem residue_window_checked_13 :
    checkElevenResidueWindow 13312 1024 = true := by
  decide +kernel

theorem residue_window_checked_14 :
    checkElevenResidueWindow 14336 1024 = true := by
  decide +kernel

theorem residue_window_checked_15 :
    checkElevenResidueWindow 15360 1024 = true := by
  decide +kernel

theorem residue_window_checked_16 :
    checkElevenResidueWindow 16384 1024 = true := by
  decide +kernel

end OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues
