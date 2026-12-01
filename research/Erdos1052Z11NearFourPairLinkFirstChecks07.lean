import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem firstPart35_checked : firstPart35.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart36_checked : firstPart36.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart37_checked : firstPart37.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart38_checked : firstPart38.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

theorem firstPart39_checked : firstPart39.all (nearLinkCheckOddPart firstRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
