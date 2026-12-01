import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem secondPart35_checked : secondPart35.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart36_checked : secondPart36.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart37_checked : secondPart37.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart38_checked : secondPart38.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart39_checked : secondPart39.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
