import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem secondPart10_checked : secondPart10.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart11_checked : secondPart11.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart12_checked : secondPart12.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart13_checked : secondPart13.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart14_checked : secondPart14.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
