import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem firstPart30_checked : firstPart30.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart31_checked : firstPart31.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart32_checked : firstPart32.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart33_checked : firstPart33.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart34_checked : firstPart34.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
