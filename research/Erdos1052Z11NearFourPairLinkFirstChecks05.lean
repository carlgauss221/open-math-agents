import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem firstPart25_checked : firstPart25.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart26_checked : firstPart26.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart27_checked : firstPart27.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart28_checked : firstPart28.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart29_checked : firstPart29.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
