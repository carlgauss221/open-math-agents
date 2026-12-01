import Erdos1052Z11NearFourPairLinkMultipliers

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6000

theorem first_r_checked : nearLinkRCheck 57541523965341613 = true := by decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
