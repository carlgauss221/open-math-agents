import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem secondPart25_checked : secondPart25.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart26_checked : secondPart26.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart27_checked : secondPart27.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart28_checked : secondPart28.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart29_checked : secondPart29.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
