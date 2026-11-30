import Erdos1052Z11NearMixedSecondNearCheck042
import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareSecondNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem modularSecondNearHeads73Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,527497616439822516223,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads73Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,527497616439822516223,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads73Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,527497616439822516223,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads73Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,527497616439822516223,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads73Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,527497616439822516223,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads73Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,527497616439822516223,2721148123422585257983) = true := by
  decide +kernel

theorem modularSecondNearHeads73Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,527497616439822516223,3011361496229313396223) = true := by
  decide +kernel

theorem modularSecondNearHeads73Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,527497616439822516223,4380161736887551497871) = true := by
  decide +kernel

theorem modularSecondNearHeads73Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,527497616439822516223,4633559988187553595391) = true := by
  decide +kernel

theorem modularSecondNearHeads73Checked :
    squareSecondNearHeads73.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads73, List.all_cons, List.all_nil, modularSecondNearHeads73Row0Complete, modularSecondNearHeads73Row1Complete, modularSecondNearHeads73Row2Complete, modularSecondNearHeads73Row3Complete, modularSecondNearHeads73Row4Complete, modularSecondNearHeads73Row5Complete, modularSecondNearHeads73Row6Complete, modularSecondNearHeads73Row7Complete, modularSecondNearHeads73Row8Complete, modularSecondNearHeads73Row9Complete, Bool.and_self]

theorem modularSecondNearHeads74Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,574669824898593973831,648147725985517666303) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
