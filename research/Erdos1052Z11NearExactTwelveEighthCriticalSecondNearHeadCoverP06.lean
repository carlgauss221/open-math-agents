import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadsP6Eq :
    (criticalSecondChoices 57541523968855453 25364273089539473407 421232720687428272127).flatMap (fun q => (criticalThirdChoices 57541523968855453 25364273089539473407 421232720687428272127 q).map fun r => (421232720687428272127,q,r)) = secondNearHeadsP6 := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
