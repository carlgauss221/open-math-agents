import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem firstPart10_checked : firstPart10.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart11_checked : firstPart11.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart12_checked : firstPart12.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart13_checked : firstPart13.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart14_checked : firstPart14.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
