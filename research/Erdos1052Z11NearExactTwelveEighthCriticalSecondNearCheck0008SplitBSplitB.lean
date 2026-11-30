import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0008SplitBSplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0008SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock22OK :
    secondNearHeadBlock22.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

theorem secondNearHeadBlock23S0 :
    (((criticalFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1684930904856882839551,3011361496229313396223])).drop 0).take 2).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1684930904856882839551,3011361496229313396223]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
