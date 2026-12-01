import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem secondPart50_checked : secondPart50.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart51_checked : secondPart51.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart52_checked : secondPart52.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart53_checked : secondPart53.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart54_checked : secondPart54.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
