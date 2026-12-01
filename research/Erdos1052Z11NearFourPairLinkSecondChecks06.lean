import Erdos1052Z11NearFourPairLinkData

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6000

theorem secondPart30_checked : secondPart30.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart31_checked : secondPart31.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart32_checked : secondPart32.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart33_checked : secondPart33.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

theorem secondPart34_checked : secondPart34.all (nearLinkCheckOddPart secondRows) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
