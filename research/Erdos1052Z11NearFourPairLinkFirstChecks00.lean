import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem firstPart00_checked : firstPart00.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart01_checked : firstPart01.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart02_checked : firstPart02.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart03_checked : firstPart03.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart04_checked : firstPart04.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
