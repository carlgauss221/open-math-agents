import Erdos1052Z11FiveLargeElevenResidueWindowKernel

namespace OMA.Erdos1052Z11SixLargeOneNonseedResidues

open OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues (checkElevenResidueWindow)

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 100000

theorem six_large_eleven_window_checked_35 :
    checkElevenResidueWindow 35840 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_36 :
    checkElevenResidueWindow 36864 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_37 :
    checkElevenResidueWindow 37888 1024 = true := by
  decide +kernel

theorem six_large_eleven_window_checked_38 :
    checkElevenResidueWindow 38912 1024 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeOneNonseedResidues
