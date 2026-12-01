import Erdos1052Z11FiveLargeElevenResidueWindowKernel

namespace OMA.Erdos1052Z11SixLargeOneNonseedResidues

open OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues (checkElevenResidueWindow)

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 100000

theorem six_large_eleven_window_checked_23 :
    checkElevenResidueWindow 23552 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_24 :
    checkElevenResidueWindow 24576 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_25 :
    checkElevenResidueWindow 25600 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_26 :
    checkElevenResidueWindow 26624 1024 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeOneNonseedResidues
