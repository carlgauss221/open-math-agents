import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNearFirstChoices :
    criticalFirstChoices 57541523965341613 25364273089539473407 = [111400390403704158943, 117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013] := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
