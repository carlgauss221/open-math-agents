import Erdos1052Z11FiveLargeElevenResidueWindowKernel

namespace OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 60000

theorem residue_window_checked_05 :
    checkElevenResidueWindow 5120 1024 = true := by
  decide +kernel

theorem residue_window_checked_06 :
    checkElevenResidueWindow 6144 1024 = true := by
  decide +kernel

theorem residue_window_checked_07 :
    checkElevenResidueWindow 7168 1024 = true := by
  decide +kernel

theorem residue_window_checked_08 :
    checkElevenResidueWindow 8192 1024 = true := by
  decide +kernel

end OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues
