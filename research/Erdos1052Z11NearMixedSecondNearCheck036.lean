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

theorem modularSecondNearHeads67Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,487300670404803166207,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads67Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,487300670404803166207,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads67Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,487300670404803166207,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads67Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,487300670404803166207,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads67Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,487300670404803166207,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads67Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,487300670404803166207,2721148123422585257983) = true := by
  decide +kernel

theorem modularSecondNearHeads67Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,487300670404803166207,3011361496229313396223) = true := by
  decide +kernel

theorem modularSecondNearHeads67Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,487300670404803166207,4380161736887551497871) = true := by
  decide +kernel

theorem modularSecondNearHeads67Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,487300670404803166207,4633559988187553595391) = true := by
  decide +kernel

theorem modularSecondNearHeads67Checked :
    squareSecondNearHeads67.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads67, List.all_cons, List.all_nil, modularSecondNearHeads67Row0Complete, modularSecondNearHeads67Row1Complete, modularSecondNearHeads67Row2Complete, modularSecondNearHeads67Row3Complete, modularSecondNearHeads67Row4Complete, modularSecondNearHeads67Row5Complete, modularSecondNearHeads67Row6Complete, modularSecondNearHeads67Row7Complete, modularSecondNearHeads67Row8Complete, Bool.and_self]

theorem modularSecondNearHeads68Row0Fourth0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 (nearPrefixProducts 57541523968855453 25364273089539473407 [177917354031751407391,527497616439822516223,574669824898593973831])).drop 0).take 3).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (177917354031751407391,527497616439822516223,574669824898593973831)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
