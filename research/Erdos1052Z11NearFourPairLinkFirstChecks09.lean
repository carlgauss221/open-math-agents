import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem firstPart45_checked : firstPart45.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart46_checked : firstPart46.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart47_checked : firstPart47.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart48_checked : firstPart48.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart49_checked : firstPart49.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
