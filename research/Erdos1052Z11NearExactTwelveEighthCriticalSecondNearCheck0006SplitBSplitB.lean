import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0006SplitBSplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0006SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock15OK :
    secondNearHeadBlock15.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [secondNearHeadBlock15, List.all_cons, List.all_nil, secondNearHeadBlock15Complete, Bool.and_self]

theorem secondNearHeadBlock16OK :
    secondNearHeadBlock16.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

theorem secondNearHeadBlock17S0 :
    (((criticalFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1545350439897193424527,4380161736887551497871])).drop 0).take 3).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1545350439897193424527,4380161736887551497871]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
