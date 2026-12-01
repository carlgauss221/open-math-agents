import Erdos1052Z11FiveLargeElevenResidueWindowKernel

namespace OMA.Erdos1052Z11SixLargeOneNonseedResidues

open OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues (checkElevenResidueWindow)

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 100000

theorem six_large_eleven_window_checked_39 :
    checkElevenResidueWindow 39936 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_40 :
    checkElevenResidueWindow 40960 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_41 :
    checkElevenResidueWindow 41984 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_42 :
    checkElevenResidueWindow 43008 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeOneNonseedResidues
