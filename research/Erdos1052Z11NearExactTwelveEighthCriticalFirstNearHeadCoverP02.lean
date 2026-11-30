import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNearHeadsP2Eq :
    (criticalSecondChoices 57541523965341613 25364273089539473407 177917354031751407391).flatMap (fun q => (criticalThirdChoices 57541523965341613 25364273089539473407 177917354031751407391 q).map fun r => (177917354031751407391,q,r)) = firstNearHeadsP2 := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
