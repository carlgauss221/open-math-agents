import Erdos1052Z11FiveLargeElevenResidueWindowKernel

namespace OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 60000

theorem residue_window_checked_09 :
    checkElevenResidueWindow 9216 1024 = true := by
  decide +kernel

theorem residue_window_checked_10 :
    checkElevenResidueWindow 10240 1024 = true := by
  decide +kernel

theorem residue_window_checked_11 :
    checkElevenResidueWindow 11264 1024 = true := by
  decide +kernel

theorem residue_window_checked_12 :
    checkElevenResidueWindow 12288 1024 = true := by
  decide +kernel

end OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues
