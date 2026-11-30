import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNearHeadsP9Eq :
    (criticalSecondChoices 57541523965341613 25364273089539473407 498650091216252698623).flatMap (fun q => (criticalThirdChoices 57541523965341613 25364273089539473407 498650091216252698623 q).map fun r => (498650091216252698623,q,r)) = firstNearHeadsP9 := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
