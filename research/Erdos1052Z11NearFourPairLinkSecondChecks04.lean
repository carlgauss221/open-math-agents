import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem secondPart20_checked : secondPart20.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart21_checked : secondPart21.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart22_checked : secondPart22.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart23_checked : secondPart23.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart24_checked : secondPart24.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
