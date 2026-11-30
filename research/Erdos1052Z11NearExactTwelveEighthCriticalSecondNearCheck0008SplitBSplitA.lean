import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0008SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock20OK :
    secondNearHeadBlock20.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [secondNearHeadBlock20, List.all_cons, List.all_nil, secondNearHeadBlock20Complete, Bool.and_self]

theorem secondNearHeadBlock21OK :
    secondNearHeadBlock21.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
