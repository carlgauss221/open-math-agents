import Erdos1052Z11FiveLargeElevenResidueWindowKernel

namespace OMA.Erdos1052Z11SixLargeOneNonseedResidues

open OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues (checkElevenResidueWindow)

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 100000

theorem six_large_eleven_window_checked_31 :
    checkElevenResidueWindow 31744 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_32 :
    checkElevenResidueWindow 32768 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_33 :
    checkElevenResidueWindow 33792 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_34 :
    checkElevenResidueWindow 34816 1024 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeOneNonseedResidues
