import Erdos1052Z11FiveLargeElevenResidueWindowKernel

namespace OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 60000

theorem residue_window_checked_01 :
    checkElevenResidueWindow 1024 1024 = true := by
  decide +kernel

theorem residue_window_checked_02 :
    checkElevenResidueWindow 2048 1024 = true := by
  decide +kernel

theorem residue_window_checked_03 :
    checkElevenResidueWindow 3072 1024 = true := by
  decide +kernel

theorem residue_window_checked_04 :
    checkElevenResidueWindow 4096 1024 = true := by
  decide +kernel

end OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues
