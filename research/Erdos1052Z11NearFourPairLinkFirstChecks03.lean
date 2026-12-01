import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem firstPart15_checked : firstPart15.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart16_checked : firstPart16.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart17_checked : firstPart17.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart18_checked : firstPart18.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart19_checked : firstPart19.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
