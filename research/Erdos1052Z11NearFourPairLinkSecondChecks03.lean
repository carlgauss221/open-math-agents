import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem secondPart15_checked : secondPart15.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart16_checked : secondPart16.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart17_checked : secondPart17.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart18_checked : secondPart18.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart19_checked : secondPart19.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
