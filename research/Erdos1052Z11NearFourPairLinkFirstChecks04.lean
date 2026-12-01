import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem firstPart20_checked : firstPart20.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart21_checked : firstPart21.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart22_checked : firstPart22.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart23_checked : firstPart23.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart24_checked : firstPart24.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
