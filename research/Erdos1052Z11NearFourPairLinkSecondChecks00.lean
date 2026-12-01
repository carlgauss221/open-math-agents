import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem secondPart00_checked : secondPart00.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart01_checked : secondPart01.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart02_checked : secondPart02.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart03_checked : secondPart03.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart04_checked : secondPart04.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
