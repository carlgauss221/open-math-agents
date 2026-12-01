import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem secondPart45_checked : secondPart45.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart46_checked : secondPart46.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart47_checked : secondPart47.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart48_checked : secondPart48.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart49_checked : secondPart49.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
