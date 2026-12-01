import Erdos1052Z11FiveLargeElevenResidueWindowKernel

namespace OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 60000

theorem residue_window_checked_00 :
    checkElevenResidueWindow 0 1024 = true := by
  decide +kernel

end OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues
