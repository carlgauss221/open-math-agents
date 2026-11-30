import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadsP7Eq :
    (criticalSecondChoices 57541523968855453 25364273089539473407 487300670404803166207).flatMap (fun q => (criticalThirdChoices 57541523968855453 25364273089539473407 487300670404803166207 q).map fun r => (487300670404803166207,q,r)) = secondNearHeadsP7 := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
