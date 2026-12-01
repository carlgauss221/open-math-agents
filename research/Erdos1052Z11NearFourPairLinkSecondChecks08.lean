import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem secondPart40_checked : secondPart40.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart41_checked : secondPart41.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart42_checked : secondPart42.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart43_checked : secondPart43.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart44_checked : secondPart44.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
