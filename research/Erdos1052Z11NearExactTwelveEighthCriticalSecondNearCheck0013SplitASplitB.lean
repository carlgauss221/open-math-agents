import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0013SplitASplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0012
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock30OK :
    secondNearHeadBlock30.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [secondNearHeadBlock30, List.all_cons, List.all_nil, secondNearHeadBlock30Complete, Bool.and_self]

theorem secondNearHeadBlock31S0 :
    (((criticalFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1729323243444820508671,4633559988187553595391])).drop 0).take 2).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1729323243444820508671,4633559988187553595391]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
