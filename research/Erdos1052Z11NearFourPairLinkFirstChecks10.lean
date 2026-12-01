import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem firstPart50_checked : firstPart50.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart51_checked : firstPart51.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart52_checked : firstPart52.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart53_checked : firstPart53.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart54_checked : firstPart54.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
