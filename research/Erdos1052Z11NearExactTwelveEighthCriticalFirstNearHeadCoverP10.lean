import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNearHeadsP10Eq :
    (criticalSecondChoices 57541523965341613 25364273089539473407 527497616439822516223).flatMap (fun q => (criticalThirdChoices 57541523965341613 25364273089539473407 527497616439822516223 q).map fun r => (527497616439822516223,q,r)) = firstNearHeadsP10 := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
