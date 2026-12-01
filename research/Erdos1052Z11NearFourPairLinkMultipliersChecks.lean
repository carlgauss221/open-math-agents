import Erdos1052Z11NearFourPairLinkMultipliersFirst
import Erdos1052Z11NearFourPairLinkMultipliersSecond

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6000

theorem first_x_checked : nearLinkXCheck 57541523965341613 = true := by decide +kernel
theorem second_x_checked : nearLinkXCheck 57541523968855453 = true := by decide +kernel

theorem first_seed_rows : (nearLinkRows 57541523965341613).map (fun r => (r.base, r.index)) =
    nearFourPairLinkIndices := by decide +kernel
theorem second_seed_rows : (nearLinkRows 57541523968855453).map (fun r => (r.base, r.index)) =
    nearFourPairLinkIndices := by decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
