import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem secondPart05_checked : secondPart05.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart06_checked : secondPart06.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart07_checked : secondPart07.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart08_checked : secondPart08.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart09_checked : secondPart09.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
