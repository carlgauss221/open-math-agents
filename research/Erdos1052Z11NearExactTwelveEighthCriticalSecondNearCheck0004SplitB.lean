import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0004SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0003
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock9OK :
    secondNearHeadBlock9.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [secondNearHeadBlock9, List.all_cons, List.all_nil, secondNearHeadBlock9Complete, Bool.and_self]

theorem secondNearHeadBlock10OK :
    secondNearHeadBlock10.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

theorem secondNearHeadBlock11OK :
    secondNearHeadBlock11.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

theorem secondNearHeadBlock12S0 :
    (((criticalFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1534538522631621049663,4380161736887551497871])).drop 0).take 2).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1534538522631621049663,4380161736887551497871]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
