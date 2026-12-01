import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem firstPart40_checked : firstPart40.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart41_checked : firstPart41.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart42_checked : firstPart42.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart43_checked : firstPart43.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart44_checked : firstPart44.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
