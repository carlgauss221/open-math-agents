import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem firstPart05_checked : firstPart05.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart06_checked : firstPart06.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart07_checked : firstPart07.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart08_checked : firstPart08.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart09_checked : firstPart09.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
