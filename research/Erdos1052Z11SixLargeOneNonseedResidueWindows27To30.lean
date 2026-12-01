import Erdos1052Z11FiveLargeElevenResidueWindowKernel

namespace OMA.Erdos1052Z11SixLargeOneNonseedResidues

open OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues (checkElevenResidueWindow)

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 100000

theorem six_large_eleven_window_checked_27 :
    checkElevenResidueWindow 27648 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_28 :
    checkElevenResidueWindow 28672 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_29 :
    checkElevenResidueWindow 29696 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_30 :
    checkElevenResidueWindow 30720 1024 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeOneNonseedResidues
