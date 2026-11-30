import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0010SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0009
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock24OK :
    secondNearHeadBlock24.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [secondNearHeadBlock24, List.all_cons, List.all_nil, secondNearHeadBlock24Complete, Bool.and_self]

theorem secondNearHeadBlock25S0 :
    (((criticalFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1684930904856882839551,4633559988187553595391])).drop 0).take 1).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1684930904856882839551,4633559988187553595391]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
