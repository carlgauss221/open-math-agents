import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearCheck0007SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNearHeadBlock10S0 :
    (((criticalFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 (nearPrefixProducts 57541523965341613 25364273089539473407 [111400390403704158943,3011361496229313396223,19606468684492554823507])).drop 0).take 1).all (fun s => criticalAtFourth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 19606468684492554823507 s (extendProducts (nearPrefixProducts 57541523965341613 25364273089539473407 [111400390403704158943,3011361496229313396223,19606468684492554823507]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
