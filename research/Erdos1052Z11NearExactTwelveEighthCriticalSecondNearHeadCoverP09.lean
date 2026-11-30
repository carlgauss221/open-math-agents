import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadsP9Eq :
    (criticalSecondChoices 57541523968855453 25364273089539473407 574669824898593973831).flatMap (fun q => (criticalThirdChoices 57541523968855453 25364273089539473407 574669824898593973831 q).map fun r => (574669824898593973831,q,r)) = secondNearHeadsP9 := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
